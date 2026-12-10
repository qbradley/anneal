-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Expected
import Anneal.MirWp.V2StepShield
import Anneal.MirWp.ProofErgonomics

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

-- The producer omits only an unprojected argument mention. Its evaluation is
-- a stuttering step on an immediate argument, independently of its value.
theorem argument_mention_is_nop {body : Body} {frame : FrameState}
    {mem : MemoryState} {cm : CallerMemory} {arg : Nat} {ty : MirTy}
    {value : Option Val}
    (hTy : Trusted.MirSemantics.getElem? body.locals arg = some ty)
    (hSlot : Trusted.MirSemantics.getElem? frame.locals arg =
      some (.immediate value))
    (hSupported : isSupportedV2LocalTy ty = true) :
    evalStatementV2 body frame mem cm (.placeMention ⟨arg, []⟩) =
      evalStatementV2 body frame mem cm .nop := by
  unfold evalStatementV2
  dsimp only
  rw [readPlaceV2_copy_local hTy hSlot hSupported]
  rfl

theorem invalid_eager_error_rejected :
    initStateV2 (entryProgForBody Captured.program 1)
      { args := [.optionVal (some (.scalar ⟨.i8, false, 7⟩)), .unit] } =
      .error .unsupported := rfl

theorem invalid_some_payload_rejected :
    initStateV2 (entryProgForBody Captured.program 1)
      { args := [.optionVal (some .unit), .tuple []] } =
      .error .unsupported := rfl

private theorem one_truncated :
    truncateBits .isize (BitVec.ofNat 128 1) = BitVec.ofNat 128 1 :=
  truncateBits_ofNat_of_lt .isize (Nat.le_of_ble_eq_true rfl)

private theorem one_valid :
    checkValV2 (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)
      (.int .isize true) = true :=
  checkValV2_int_iff.mpr ⟨_, rfl, one_truncated⟩

private theorem some_branch :
    evalSwitchBranches .isize (BitVec.ofNat 128 1) 1
      [(BitVec.ofNat 128 0, 2), (BitVec.ofNat 128 1, 3)] = .ok 3 := by
  rw [evalSwitchBranches_cons_miss rfl (by rw [one_truncated]; rfl)]
  exact evalSwitchBranches_cons_match one_truncated one_truncated

private theorem imported_none (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q)
    (hArgs : q.args = [.optionVal none, .tuple []]) :
    ∃ fuel, execProgV2 (entryProgForBody Captured.program 1) fuel q
      (fun out => out =
        .returned ⟨.adtVal 1 (.tuple [.tuple []]), q.callerMem⟩) := by
  have hInit := initStateV2_ok_of_admitted
    (p := entryProgForBody Captured.program 1) rfl (by decide) hValid
  rw [hArgs] at hInit
  apply execProgV2_of_runsV2 hInit
  repeat apply runsV2_step (by rfl)
  apply runsV2_done
    (evalStepV2_return_entry_ok hValid.1 rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl)
  rfl

private theorem imported_some (q : Query) (bits : BitVec 128)
    (hValid : ValidEntryArgsV2 Captured.body_1 q)
    (hArgs : q.args =
      [.optionVal (some (.scalar ⟨.i8, false, bits⟩)), .tuple []])
    (hCheck : checkValV2 (.scalar ⟨.i8, false, bits⟩) (.int .i8 false) = true) :
    ∃ fuel, execProgV2 (entryProgForBody Captured.program 1) fuel q
      (fun out => out =
        .returned ⟨.adtVal 0 (.tuple [.scalar ⟨.i8, false, bits⟩]),
          q.callerMem⟩) := by
  have hInit := initStateV2_ok_of_admitted
    (p := entryProgForBody Captured.program 1) rfl (by decide) hValid
  rw [hArgs] at hInit
  apply execProgV2_of_runsV2 hInit
  apply runsV2_step (by rfl)
  apply runsV2_step (by rfl)
  apply runsV2_step
    (evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok one_valid rfl rfl))
  apply runsV2_step
    (evalStepV2_switchInt_scalar rfl rfl rfl rfl rfl rfl some_branch)
  apply runsV2_step (by rfl)
  apply runsV2_step
    (evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok hCheck rfl rfl))
  apply runsV2_step (by rfl)
  apply runsV2_step
    (evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok hCheck rfl rfl))
  have hResult : checkValV2
      (.adtVal 0 (.tuple [.scalar ⟨.i8, false, bits⟩])) Captured.ty_3 = true := by
    change (checkValV2 (.scalar ⟨.i8, false, bits⟩) (.int .i8 false) &&
      true) = true
    rw [hCheck]
    rfl
  apply runsV2_step
    (evalStepV2_assign_local rfl rfl rfl rfl
      (by
        change (if !(checkValV2 (.scalar ⟨.i8, false, bits⟩)
          (.int .i8 false) && true) then _ else _) = _
        rw [hCheck]
        rfl)
      (writePlaceDestV2_immediate_ok hResult rfl rfl))
  apply runsV2_step (by rfl)
  apply runsV2_step (by rfl)
  apply runsV2_step (by rfl)
  apply runsV2_step (by rfl)
  apply runsV2_step (by rfl)
  apply runsV2_done
    (evalStepV2_return_entry_ok hValid.1 rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl)
  rfl

private theorem caller_none (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q)
    (hArgs : q.args = [.optionVal none, .tuple []]) :
    ∃ fuel, execProgV2 (entryProgForBody Captured.program 0) fuel q
      (fun out => out =
        .returned ⟨.adtVal 1 (.tuple [.tuple []]), q.callerMem⟩) := by
  have hInit := initStateV2_ok_of_admitted
    (p := entryProgForBody Captured.program 0) rfl (by decide) hValid
  rw [hArgs] at hInit
  apply execProgV2_of_runsV2 hInit
  repeat apply runsV2_step (by rfl)
  apply runsV2_done
    (evalStepV2_return_entry_ok hValid.1 rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl)
  rfl

private theorem caller_some (q : Query) (bits : BitVec 128)
    (hValid : ValidEntryArgsV2 Captured.body_0 q)
    (hArgs : q.args =
      [.optionVal (some (.scalar ⟨.i8, false, bits⟩)), .tuple []])
    (hCheck : checkValV2 (.scalar ⟨.i8, false, bits⟩) (.int .i8 false) = true) :
    ∃ fuel, execProgV2 (entryProgForBody Captured.program 0) fuel q
      (fun out => out =
        .returned ⟨.adtVal 0 (.tuple [.scalar ⟨.i8, false, bits⟩]),
          q.callerMem⟩) := by
  have hOption :
      checkValV2 (.optionVal (some (.scalar ⟨.i8, false, bits⟩)))
        (.option (.int .i8 false)) = true := hCheck
  have hInit := initStateV2_ok_of_admitted
    (p := entryProgForBody Captured.program 0) rfl (by decide) hValid
  rw [hArgs] at hInit
  apply execProgV2_of_runsV2 hInit
  apply runsV2_step (by rfl)
  apply runsV2_step
    (evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok hOption rfl rfl))
  apply runsV2_step (by rfl)
  apply runsV2_step (by rfl)
  apply runsV2_step
    (evalStepV2_call_ok_imm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl (by
        change (checkValV2 (.scalar ⟨.i8, false, bits⟩)
          (.int .i8 false) && (true && true)) = true
        rw [hCheck]
        rfl)
      rfl rfl rfl rfl rfl rfl)
  dsimp only [stackStateV2, frameV2, callFrameV2]
  apply runsV2_step (by rfl)
  apply runsV2_step (by rfl)
  apply runsV2_step
    (evalStepV2_assign_local_callers rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok one_valid rfl rfl))
  apply runsV2_step
    (evalStepV2_switchInt_scalar_callers rfl rfl rfl rfl rfl rfl some_branch)
  apply runsV2_step (by rfl)
  apply runsV2_step
    (evalStepV2_assign_local_callers rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok hCheck rfl rfl))
  apply runsV2_step (by rfl)
  apply runsV2_step
    (evalStepV2_assign_local_callers rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok hCheck rfl rfl))
  dsimp only [stackStateV2, frameV2, callFrameV2]
  have hResult : checkValV2
      (.adtVal 0 (.tuple [.scalar ⟨.i8, false, bits⟩])) Captured.ty_3 = true := by
    change (checkValV2 (.scalar ⟨.i8, false, bits⟩) (.int .i8 false) &&
      true) = true
    rw [hCheck]
    rfl
  apply runsV2_step
    (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (by
        change (if !(checkValV2 (.scalar ⟨.i8, false, bits⟩)
          (.int .i8 false) && true) then _ else _) = _
        rw [hCheck]
        rfl)
      (writePlaceDestV2_immediate_ok hResult rfl rfl))
  apply runsV2_step (by rfl)
  apply runsV2_step (by rfl)
  apply runsV2_step (by rfl)
  apply runsV2_step (by rfl)
  apply runsV2_step (by rfl)
  dsimp only [stackStateV2, frameV2, callFrameV2]
  apply runsV2_step
    (evalStepV2_return_call_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (writePlaceV2_immediate_ok hResult rfl rfl))
  apply runsV2_step (by rfl)
  apply runsV2_step (by rfl)
  apply runsV2_done
    (evalStepV2_return_entry_ok hValid.1 rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl)
  rfl

private theorem run_conversion (entry : Nat) (body : Body) (q : Query)
    (hParams : (body.locals.drop 1).take body.argumentCount =
      [.option (.int .i8 false), Captured.ty_1])
    (hValid : ValidEntryArgsV2 body q)
    (hNone : q.args = [.optionVal none, .tuple []] →
      ∃ fuel, execProgV2 (entryProgForBody Captured.program entry) fuel q
        (fun out => out =
          .returned ⟨.adtVal 1 (.tuple [.tuple []]), q.callerMem⟩))
    (hSome : ∀ bits : BitVec 128,
      q.args = [.optionVal (some (.scalar ⟨.i8, false, bits⟩)), .tuple []] →
      checkValV2 (.scalar ⟨.i8, false, bits⟩) (.int .i8 false) = true →
      ∃ fuel, execProgV2 (entryProgForBody Captured.program entry) fuel q
        (fun out => out =
          .returned ⟨.adtVal 0 (.tuple [.scalar ⟨.i8, false, bits⟩]),
            q.callerMem⟩)) :
    Spec.ReturnsConversion (entryProgForBody Captured.program entry) q := by
  have hMatch := hValid.2.1
  rw [hParams] at hMatch
  let ⟨v, e, hArgs, hValue, hError⟩ :=
    checkArgsMatchV2_pair_inv hMatch
  let ⟨fields, hErrorEq, hFields⟩ := checkValV2_struct_iff.mp hError
  cases fields with
  | cons _ _ => cases hFields
  | nil =>
    subst hErrorEq
    cases checkValV2_option_iff.mp hValue with
    | inl hAbsent =>
      subst hAbsent
      unfold Spec.ReturnsConversion
      rw [hArgs]
      dsimp only [Spec.ReturnsConversion, Spec.converted]
      let ⟨_, hExec⟩ := hNone hArgs
      let ⟨hWf, hBeh, hNdiv, _⟩ := spec_and_behaviorV2_of_exec_eq hExec
      exact ⟨hWf, hBeh, hNdiv⟩
    | inr hPresent =>
      let ⟨value, hSomeEq, hCheck⟩ := hPresent
      subst hSomeEq
      let ⟨bits, hScalar, hTrunc⟩ := checkValV2_int_iff.mp hCheck
      subst hScalar
      unfold Spec.ReturnsConversion
      rw [hArgs]
      dsimp only [Spec.ReturnsConversion, Spec.converted]
      let ⟨_, hExec⟩ := hSome bits hArgs hCheck
      let ⟨hWf, hBeh, hNdiv, _⟩ := spec_and_behaviorV2_of_exec_eq hExec
      exact ⟨hWf, hBeh, hNdiv⟩

private theorem run_imported (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    Spec.ReturnsConversion (entryProgForBody Captured.program 1) q :=
  run_conversion 1 Captured.body_1 q rfl hValid
    (imported_none q hValid) (fun bits => imported_some q bits hValid)

private theorem run_caller (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    Spec.ReturnsConversion (entryProgForBody Captured.program 0) q :=
  run_conversion 0 Captured.body_0 q rfl hValid
    (caller_none q hValid) (fun bits => caller_some q bits hValid)

private theorem conversion_safe {p : Program} {q : Query}
    (h : Spec.ReturnsConversion p q) : WellFormedV2 p q := by
  unfold Spec.ReturnsConversion at h
  split at h
  · exact h.1
  · exact False.elim h

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      cases hBody
      exact ⟨rfl, rfl, fun q hValid _ => conversion_safe (run_caller q hValid)⟩
    | succ next =>
      cases next with
      | zero =>
        cases hBody
        exact ⟨rfl, rfl, fun q hValid _ => conversion_safe (run_imported q hValid)⟩
      | succ _ => cases hBody
  · intro q hValid
    exact run_caller q hValid

end Proof
