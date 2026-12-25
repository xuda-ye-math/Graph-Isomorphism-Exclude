module

public import GIReduce.LogSquared.Coordinates.LinearIndex

@[expose] public section

/-! # Displayed source data for a cross-characteristic fourth-power list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
open GI.LogSquared.Models GI.FiniteAlgebra Module
open Matrix GI.ClassicalGroup
open _root_.CFSG.Open GI.Simple.ClassicalBridge
open scoped MatrixGroups

namespace Readout

variable {T E X : Type} [Group T] [Field E] [DecidableEq E]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {J : Subgroup (MulAut T)} (Q : ProjectiveRight E J X)

structure Inputs (_ : ProjectiveRight E J X) where
  vectors : List X
  forms : List (Dual E X)
  generators : List J
  spans : Spans E vectors
  separates : Spans E forms
  generates : listGroup generators = ⊤

abbrev Output := {s : List (Fourth E (Dual E X)) // FourthLines Q s}

def found (u : Option (List (Fourth E (Dual E X))))
    (h : ∃ t, u = some t ∧ FourthLines Q t) : Output Q :=
  ⟨u.getD [],by obtain ⟨t,ht,hg⟩ := h; rw [ht]; exact hg⟩

end Readout

end GI.LogSquared.Coordinates.Native
end
