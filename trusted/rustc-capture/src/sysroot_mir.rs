// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Import runtime-equivalent const-function MIR from the pinned sysroot.

use rustc_middle::{
    mir,
    ty::{self, TyCtxt, TypeVisitableExt, TypingEnv},
};
use rustc_span::def_id::DefId;

use crate::extract;

/// Resolve the closed set of sysroot functions whose actual MIR is captured.
///
/// `Option::ok_or` evaluates its error eagerly and drops it on `Some`.
/// Keep integer payloads and fieldless, drop-free errors until other payloads
/// and destructors have corresponding capture and proof coverage.
/// "Some(v) => Ok(v)," and "None => Err(err),"
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L1334-L1339
pub(crate) fn resolve<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ty::Instance<'tcx>>, String> {
    if extract::core_def_path(tcx, def).as_deref() != Some("core::option::Option::<T>::ok_or") {
        return Ok(None);
    }
    let [ok, err] = args.as_slice() else {
        return Err("unexpected type arguments in Option::ok_or".into());
    };
    if !ok.as_type().is_some_and(|t| matches!(t.kind(), ty::Int(_) | ty::Uint(_)))
        || !err.as_type().is_some_and(|t| {
            matches!(t.kind(), ty::Adt(d, _) if d.is_struct()
                && d.non_enum_variant().fields.is_empty())
                && !t.needs_drop(tcx, typing_env)
        })
    {
        return Err("Option::ok_or requires an integer and a drop-free fieldless struct".into());
    }
    if args.has_non_region_param() || args.has_non_region_infer() || args.references_error() {
        return Err("imported sysroot arguments must be concrete".into());
    }
    let instance = ty::Instance::try_resolve(tcx, typing_env, def, args)
        .map_err(|_| "failed to resolve imported sysroot function")?
        .ok_or("unresolved imported sysroot function")?;
    if instance.def != ty::InstanceKind::Item(def) || instance.args != args {
        return Err("imported sysroot function resolved to a different instance".into());
    }
    Ok(Some(instance))
}

/// Load and instantiate an authenticated body without optimizing its MIR.
///
/// RUSTC-WORKAROUND(#4365): cross-crate runtime metadata is optimized.
/// `instance_mir` selects "self.optimized_mir(def_id)" for functions. For a
/// const fn, `mir_for_ctfe` instead clones PostCleanup and applies only
/// `remap_const_eval_select` and `CtfeLimit`. Remapping leaves a `Call`;
/// counters remain `ConstEvalCounter` statements. Reject both, together with
/// promoted bodies and required constants, before interpreting the body with
/// runtime semantics.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/mod.rs#L1752-L1769
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/lib.rs#L234-L303
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/lib.rs#L480-L505
///
/// The pinned `ok_or` metadata differs from preserve-UB source capture only
/// by the omitted `PlaceMention(_1)`: an unprojected, initialized by-value
/// argument, before its discriminant read. No pointer/index computation is
/// lost. The ordinary call boundary validates both arguments, including the
/// eager error on `Some`; do not generalize this admission to other methods.
/// `argument_mention_is_nop` in the `option_ok_or` end-to-end proof fixture
/// checks the corresponding stuttering step for every supported immediate
/// argument, independently of its value.
///
/// All surviving `Drop`s must resolve to empty glue. Their unwind edges are
/// consequently dead even under `panic=unwind`; normal edges into cleanup
/// blocks are checked by the shared extractor before erasure.
pub(crate) fn load<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: ty::Instance<'tcx>,
) -> Result<mir::Body<'tcx>, String> {
    let env = TypingEnv::fully_monomorphized();
    if resolve(tcx, env, instance.def_id(), instance.args)? != Some(instance)
        || !tcx.is_const_fn(instance.def_id())
        || tcx.intrinsic(instance.def_id()).is_some()
    {
        return Err("unsupported imported sysroot instance".into());
    }
    let raw = tcx.mir_for_ctfe(instance.def_id());
    if raw.phase != mir::MirPhase::Runtime(mir::RuntimePhase::PostCleanup)
        || raw.required_consts.as_ref().is_none_or(|cs| !cs.is_empty())
        || !tcx.promoted_mir(instance.def_id()).is_empty()
    {
        return Err("imported sysroot MIR has an unsupported phase or constant dependency".into());
    }
    for block in raw.basic_blocks.iter() {
        check_ctfe_block(block)?;
    }
    let body = instance
        .try_instantiate_mir_and_normalize_erasing_regions(
            tcx,
            env,
            ty::EarlyBinder::bind(raw.clone()),
        )
        .map_err(|_| "failed to instantiate imported sysroot MIR")?;
    if body.has_non_region_param() || body.has_non_region_infer() || body.references_error() {
        return Err("imported sysroot MIR is not fully instantiated".into());
    }
    for block in body.basic_blocks.iter() {
        if let mir::TerminatorKind::Drop { place, .. } = block.terminator().kind {
            let ty = place.ty(&body.local_decls, tcx).ty;
            if ty.needs_drop(tcx, env)
                || !matches!(
                    ty::Instance::resolve_drop_glue(tcx, ty).def,
                    ty::InstanceKind::DropGlue(_, None)
                )
            {
                return Err("imported sysroot MIR requires nonempty drop glue".into());
            }
        }
    }
    Ok(body)
}

fn check_ctfe_block(block: &mir::BasicBlockData<'_>) -> Result<(), String> {
    if block.statements.iter().any(|s| matches!(s.kind, mir::StatementKind::ConstEvalCounter)) {
        return Err("imported sysroot MIR contains a CTFE counter".into());
    }
    match block.terminator().kind {
        mir::TerminatorKind::Goto { .. }
        | mir::TerminatorKind::SwitchInt { .. }
        | mir::TerminatorKind::Return
        | mir::TerminatorKind::Unreachable
        | mir::TerminatorKind::Drop { .. } => Ok(()),
        mir::TerminatorKind::UnwindResume if block.is_cleanup => Ok(()),
        _ => Err("imported sysroot MIR has unsupported control flow".into()),
    }
}

#[cfg(test)]
mod tests {
    use rustc_span::DUMMY_SP;

    use super::*;

    #[test]
    fn ctfe_counters_and_remapped_calls_are_not_runtime_bodies() {
        let source_info = mir::SourceInfo::outermost(DUMMY_SP);
        let mut block = mir::BasicBlockData::new(
            Some(mir::Terminator { source_info, kind: mir::TerminatorKind::Return }),
            false,
        );
        assert!(check_ctfe_block(&block).is_ok());
        block
            .statements
            .push(mir::Statement::new(source_info, mir::StatementKind::ConstEvalCounter));
        assert!(check_ctfe_block(&block).unwrap_err().contains("CTFE counter"));
        block.statements.clear();
        block.terminator_mut().kind = mir::TerminatorKind::Call {
            func: mir::Operand::Copy(mir::Place::return_place()),
            args: Box::new([]),
            destination: mir::Place::return_place(),
            target: Some(mir::BasicBlock::from_u32(0)),
            unwind: mir::UnwindAction::Continue,
            call_source: mir::CallSource::Normal,
            fn_span: DUMMY_SP,
        };
        assert!(check_ctfe_block(&block).unwrap_err().contains("control flow"));
        block.terminator_mut().kind = mir::TerminatorKind::UnwindResume;
        assert!(check_ctfe_block(&block).is_err());
        block.is_cleanup = true;
        assert!(check_ctfe_block(&block).is_ok());
    }
}
