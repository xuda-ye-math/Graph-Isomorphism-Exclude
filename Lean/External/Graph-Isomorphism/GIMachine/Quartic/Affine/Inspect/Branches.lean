module

public import GIMachine.Quartic.Affine.Inspect.Tests

@[expose] public section

/-!
# The three observable outcomes of a layer inspection

The strict branches retain both the projection and the exact child
generator list. The equality branch returns only its tag.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Inspect

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra
open scoped IsMulCommutative

namespace Layer

variable (z : Layer)

section Unique

variable [Subsingleton (Label z.B)]

theorem field : IsField z.B := by
  have : IsDomain z.B := Solvable.domain_of_unique
  exact Finite.isField_of_domain z.B

theorem equal_result (hc : z.central) : z.result = [false] := by
  have ht : Fintype.card (Label z.B) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  dsimp only [result,Frame.inspectLayer,Frame.inspectCenter]
  unfold central at hc
  rw [dite_eq_left ht,dite_eq_left hc]
  rfl

end Unique

theorem strict (hc : ¬ z.central) : z.M.action.intertwiners ⊤ < z.B :=
  lt_of_le_not_ge z.hle (mt (Frame.centralTest_iff z.hd z.c).mpr hc)

def extension [Subsingleton (Label z.B)] (hc : ¬z.central) : z.M.Restriction :=
  (Frame.fieldStep z.hd z.field (z.strict hc) z.hs z.hn z.c).toRestriction

theorem field_result [Subsingleton (Label z.B)] (hc : ¬z.central) :
    z.result = true :: Principal.record z.u (z.extension hc) := by
  have ht : Fintype.card (Label z.B) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  dsimp only [result,Frame.inspectLayer,Frame.inspectCenter]
  unfold central at hc
  rw [dite_eq_left ht,dite_eq_right hc]
  rfl

def summand [Nontrivial (Label z.B)] : z.M.Restriction :=
  (Frame.labelStep z.hd z.first z.hle z.hs z.hn).toRestriction

theorem label_result [Nontrivial (Label z.B)] :
    z.result = true :: Principal.record z.u z.summand := by
  have ht : ¬Fintype.card (Label z.B) ≤ 1 := not_le.mpr Fintype.one_lt_card
  dsimp only [result,Frame.inspectLayer,Frame.inspectCenter]
  rw [dite_eq_right ht]
  rfl

end Layer

end GI.RAM.First.Quartic.Inflation.Affine.Inspect
