module

public import GITheory.Group.Height.Outer.PSU.RankAction.Image

@[expose] public section

/-!
# Fixing the rank-one subgroup in the second derived subgroup

The pair stabilizer acts through the opposite-pair stabilizer in PSL₂
on the two root coefficients. Consequently its second derived subgroup
fixes the full plane image pointwise. The exchange and the split torus
are included without a restriction on the size of the fixed field.
-/

namespace GI.Height.OuterBudget.Unitary

open GI.Hermitian
open scoped MatrixGroups

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]

private theorem stable_coefficients {k : Type*} (r : k → T) (R : Subgroup T)
    (h : ∀ u, u ∈ R ↔ ∃ x, r x = u) (a : MulAut T)
    (ha : R.map a.toMonoidHom = R) (x : k) : ∃ y, a (r x) = r y := by
  have hm : a (r x) ∈ R.map a.toMonoidHom := ⟨_,(h _).mpr ⟨x,rfl⟩,rfl⟩
  rw [ha] at hm
  obtain ⟨y,hy⟩ := (h _).mp hm
  exact ⟨y,hy.symm⟩

variable [Finite F] (q : SU ι F →* T) (hk : q.ker ≤ Subgroup.center (SU ι F))
    (δ : F) (hd : δ ≠ 0) (hs : star δ = -δ)

include hk in
theorem pair_derived_range (a : pair q δ hd hs)
    (ha : a ∈ Subgroup.derivedSeries (pair q δ hd hs) 2)
    (u : T) (hu : u ∈ (RankAction.image q δ hd hs).range) : a.val u = u := by
  obtain ⟨g,rfl⟩ := hu
  apply RankAction.derived_fixed _ (RankAction.central_kernel q δ hd hs hk)
    (pair q δ hd hs) _ _ a ha g
  · intro b
    exact stable_coefficients _ _ (RankAction.opposite_iff q δ hd hs) b.val
      ((mem_pair q δ hd hs _).mp b.property).2
  intro b
  exact stable_coefficients _ _ (RankAction.root_iff q δ hd hs) b.val
    ((mem_pair q δ hd hs _).mp b.property).1

include hk in
theorem pair_derived (a : pair q δ hd hs) (ha : a ∈ Subgroup.derivedSeries (pair q δ hd hs) 2) :
    (∀ z h, a.val (q (shift 0 z h)) = q (shift 0 z h)) ∧
    a.val (q (weyl ι δ hd hs)) = q (weyl ι δ hd hs) ∧
    (∀ t ht hts, a.val (q (torus ι t ht hts)) = q (torus ι t ht hts)) := by
  have fix := pair_derived_range q hk δ hd hs a ha
  refine ⟨?_,fix _ (RankAction.weyl_mem q δ hd hs),fun t ht hts =>
    fix _ (RankAction.torus_mem q δ hd hs t ht hts)⟩
  intro z h
  obtain ⟨x,hx⟩ := (RankAction.root_iff q δ hd hs _).mp ⟨z,h,rfl⟩
  exact fix _ ⟨_,hx⟩

end GI.Height.OuterBudget.Unitary
