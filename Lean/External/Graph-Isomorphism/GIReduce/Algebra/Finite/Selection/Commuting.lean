module

public import GIReduce.Algebra.Finite.Selection.Cyclic
public import GIReduce.Algebra.Finite.Selection.Labels
public import GITheory.Algebra.Finite.Solvable.Ranges

@[expose] public section

/-!
# Effective decomposition of a commuting action

The operator algebra is computed from the generator list. Nonzero
nilpotents give a common kernel, several labels give a direct summand,
and in the field case a single cyclic span finishes the test. No
enumeration of vectors, group elements or invariant subspaces is used.
-/

namespace GI.FiniteAlgebra

open Module Solvable
open scoped IsMulCommutative

namespace Solvable

variable {A : Type*} [Ring A] [Fintype (Label A)]

theorem labels_nonempty (xs : List (Label A)) (hx : ∀ x, x ∈ xs)
    (hm : 1 < Fintype.card (Label A)) : xs ≠ [] := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hm)
  exact List.ne_nil_of_mem (hx x)

theorem other_label (hm : 1 < Fintype.card (Label A)) (b : Label A) :
    ∃ c : Label A, c ≠ b :=
  let := Fintype.one_lt_card_iff_nontrivial.mp hm
  exists_ne b

end Solvable

namespace Dispatch.Frame

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] (N : Frame p P)
    {B : Subalgebra (ZMod p) (End (ZMod p) N.V)}

def partRows (b : Label B) := N.coords.gens.map b.val.val

theorem part_exact (b : Label B) :
    rowSpan (ZMod p) (N.partRows b) = part b := by
  rw [partRows,rowSpan_map,N.coords.spans,Submodule.map_top]

def fixedCut [Fintype (Label B)] (h : N.action.Normalizes B)
    (hm : 1 < Fintype.card (Label B)) (b : Label B)
    (hb : ∀ g, (N.action.onLabels h).act b g = b) : N.Cut where
  rows := N.partRows b
  stable := by
    rw [N.part_exact]
    intro g
    rw [part,N.action.move_range h,hb]
  nonzero := by rw [N.part_exact]; exact part_nonzero b
  proper := by
    obtain ⟨c,hc⟩ := other_label hm b
    rw [N.part_exact]
    exact part_proper hc

def abelianChoice (hn : 0 < N.dimension) (ha : N.Abelian) : N.SimpleChoice := by
  let d := N.action.opCoordinates N.gens N.coords N.generated
  let _ := d.decEq
  have := N.dimension_pos_iff.mp hn
  have := N.commutes ha
  have := N.finite_operators
  by_cases h : reducedTest d
  · have := (reducedTest_iff d).mp h
    let _ := labelType d
    by_cases hm : Fintype.card (Label N.action.operators) ≤ 1
    · have := Fintype.card_le_one_iff_subsingleton.mp hm
      have := domain_of_unique (A := N.action.operators)
      exact N.cyclicChoice d hn ha
    · let b := (labels d).head (labels_nonempty _ (labels_full d) (lt_of_not_ge hm))
      exact .cut (N.fixedCut N.action.normalizes_self (lt_of_not_ge hm) b
        (N.action.conjugate_trivial N.action.normalizes_self N.action.act_mem b))
  · exact .cut (N.nilCut d hn N.action.normalizes_self h)

end Dispatch.Frame
end GI.FiniteAlgebra
