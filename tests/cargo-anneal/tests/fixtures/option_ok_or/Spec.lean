-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Trusted.MirSemantics

@[expose] public section
namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def converted (value : Option Val) (error : Val) : Val :=
  match value with
  | some v => .adtVal 0 (.tuple [v])
  | none => .adtVal 1 (.tuple [error])

def ReturnsConversion (p : Program) (q : Query) : Prop :=
  match q.args with
  | [.optionVal value, error] =>
    let out := TerminalOut.returned ⟨converted value error, q.callerMem⟩
    WellFormedV2 p q ∧ BehaviorV2 p q out ∧ ¬ DivergesV2 p q
  | _ => False

def conversion (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies p.entryDefId with
  | none => False
  | some body =>
    ∀ q, ValidEntryArgsV2 body q → ReturnsConversion p q

noncomputable def specs : SpecsV2 := ⟨fun _ _ => True, conversion⟩

end Spec
end
