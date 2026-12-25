module

public import GIReduce.Vector.Weights.Branch
public import GITheory.Vector.Recursion.Row

@[expose] public section

/-!
# Local work of a weighted row

The auxiliary search depends on the sum of the widths on the batch.
At most t additional positions each contribute at most t. This part
may be paid once per entry, independently of recursive branching.
-/

namespace GI.Position.Batches.Mixed.Vector

open GI.Tables GI.Selection GI.Primitive BudgetTest

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

namespace State

variable {W : Plan ι t} (z : State.{u} G P F W)

theorem seed_width : z.seed.card*z.level ≤ 2*(W.s.d+t) := by
  refine (Nat.mul_le_mul_right _ z.seed_spec.2).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ ((target_cost _ _).trans (Nat.add_le_add_left z.level_spec.2 _))

theorem row_width (B : Finset z.N.X) (hb : B ∈ z.p.points) :
    ∑ x ∈ B, z.N.width W.e x ≤ 2*(W.s.d+t)+t^2 := by
  obtain ⟨J,_,hi,hc,he,hb'⟩ := z.parts hb
  have heq : ∑ x ∈ J, z.N.width W.e x = J.card*z.level :=
    Finset.sum_const_nat fun x hx => (same_iff _ _).mp (hc hx)
  have hs : (B \ J).card ≤ t := by
    rw [Finset.card_sdiff_of_subset hi,he]
    omega
  have h := Finset.sum_le_card_nsmul (B \ J) (z.N.width W.e) t (fun x _ => z.widths.bounded x)
  rw [smul_eq_mul] at h
  rw [← Finset.sum_sdiff hi,heq,he,add_comm, pow_two]
  exact Nat.add_le_add z.seed_width (h.trans (Nat.mul_le_mul_right _ hs))

abbrev cellLog (W : Plan ι t) := rowLog W.D W.s.d t (vectorConstant*W.s.r^4)

theorem entry_cap (B : Finset z.N.X) (hb : B ∈ z.p.points) :
    Presentation.combined W.s B (z.N.width W.e) ≤ 2^cellLog W :=
  row_estimate ((Finset.card_le_univ B).trans z.size) (z.row_width B hb) _

theorem all_subsets : z.p.points.length ≤ 2^W.D := by
  rw [← List.toFinset_card_of_nodup z.p.distinct]
  refine (Finset.card_le_univ _).trans ?_
  rw [Fintype.card_finset]
  exact Nat.pow_le_pow_right (by decide) z.size

theorem row_threshold (B : Finset z.N.X) (_ : B ∈ z.p.points) : Nat.card B ≤ W.s.d^10 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact (Finset.card_le_univ _).trans (z.size.trans W.size)

end State
end GI.Position.Batches.Mixed.Vector
