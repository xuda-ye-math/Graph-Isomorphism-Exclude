module

public import GIReduce.Vector.Affine.Principal.Retain
public import GITheory.Vector.Affine.Principal.Drop

@[expose] public section

/-!
# Relative number of factors used by one perfect layer

The cost of retaining a large layer is measured against the dimension
of that layer algebra. The resulting inequalities can be multiplied
along a chain of centralizers.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace PerfectLayer

open Subgroup

variable {K : N.NormalNode} (u : N.PerfectLayer K)

variable [DecidableEq P] (i : u.Index) (t : u.w.Natural i)

theorem rows : Fintype.card u.Index = u.w.points.length :=
  (Fintype.card_congr u.w.index).trans (Fintype.card_fin _)

theorem positive : 0 < u.w.points.length :=
  (u.w.index (u.w.label 1)).pos

theorem even_card :
    Nat.card (u.keep i t).data.letters.Product =
      Nat.card (alternatingGroup (Fin t.n)) ^ u.w.points.length := by
  change Nat.card (u.w.Row → alternatingGroup (Fin t.n)) = _
  rw [Nat.card_fun,Nat.card_fin]

omit [DecidableEq P] in
theorem even_bound :
    Nat.card (MulAut (u.w.image i)) ≤ 2 * Nat.card (alternatingGroup (Fin t.n)) := by
  have : Nontrivial (Fin t.n) := Fin.nontrivial_iff_two_le.mpr (by have := t.large; omega)
  have h' : 7 ≤ Nat.card (Fin t.n) := by rw [Nat.card_fin]; have := t.large; omega
  rw [Nat.card_congr (MulAut.congr t.model).toEquiv,two_mul_nat_card_alternatingGroup]
  exact Nat.card_le_card_of_surjective _ (Alternating.conjugation_bijective h').surjective

omit [DecidableEq P] in
theorem aut_bound : Nat.card (MulAut (u.w.image i)) ≤ t.n.factorial := by
  have : Nontrivial (Fin t.n) := Fin.nontrivial_iff_two_le.mpr (by have := t.large; omega)
  refine (u.even_bound i t).trans ?_
  rw [two_mul_nat_card_alternatingGroup,Nat.card_perm,Nat.card_fin]

variable [Nontrivial N.V] (he : IsField (N.action.intertwiners ⊤)) (hs : N.action.Simple)

include he hs in
theorem relative :
    (∏ j : u.Index, N.action.slotDegree (u.lift j)) ≤ N.action.slotDegree u.U :=
  N.action.degree_product he u.lift u.w.upper_le (u.lift_simple he hs) (u.lift_center he)
    u.lifts_commute Finset.univ

include he hs in
theorem cost : 2 ^ u.w.points.length ≤ N.action.slotDegree u.U := by
  have h := Finset.prod_le_prod (s := Finset.univ) (fun j _ => u.degree_two he j)
  simpa only [Finset.prod_const,Finset.card_univ,u.rows] using h.trans (u.relative he hs)

include he hs in
theorem retained {R : ℕ} (hR : R ≤ (t.n / 5)^2) :
    R ^ u.w.points.length ≤ N.action.slotDegree u.U ^ 4 := by
  have h (j : u.Index) : R ≤ N.action.slotDegree (u.lift j) ^ 4 := by
    let e := (((u.w.factorEquiv j).symm.trans (u.w.factorEquiv i)).trans
      (u.w.asImage i)).trans t.model
    rw [show 4 = 2*2 from rfl,pow_mul]
    exact hR.trans (Nat.pow_le_pow_left (u.letters he j e) _)
  have h' := Finset.prod_le_prod (s := Finset.univ) (fun j _ => h j)
  rw [Finset.prod_const,Finset.card_univ,u.rows,Finset.prod_pow] at h'
  exact h'.trans (Nat.pow_le_pow_left (u.relative he hs) _)

end PerfectLayer
end GI.Vector.Affine.Frame
