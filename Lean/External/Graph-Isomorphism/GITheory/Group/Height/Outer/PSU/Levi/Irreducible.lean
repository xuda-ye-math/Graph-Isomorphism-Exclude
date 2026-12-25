module

public import GITheory.Group.Height.Outer.PSU.Levi.Motion
public import GITheory.Group.Height.Outer.PSU.Cover.Diagonal

@[expose] public section

/-!
# Irreducibility of the normalized middle action

An invariant subspace is invariant under the unscaled middle blocks.
A nontrivial single coordinate scaling isolates a nonzero coordinate.
Compensated swaps then put every coordinate vector in that subspace.
-/

namespace GI.Height.OuterBudget.Unitary.Levi

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]
    (M : Submodule F (ι → F))
    (stable : ∀ g : parabolic ι F, ∀ x ∈ M, representation g x ∈ M)

include stable in
theorem middle_mem (g : SU ι F) (hg : g ∈ parabolic ι F) {x : ι → F} (hx : x ∈ M) :
    (g.val (mid x)).2.1 ∈ M := by
  have h := M.smul_mem (front g) (stable ⟨g,hg⟩ x hx)
  rwa [representation_apply, smul_inv_smul₀ (front_ne hg)] at h

variable {z : F} (hz : star z ≠ z)

section
variable [DecidableEq ι]

include hz stable in
theorem coordinate {x : ι → F} (hx : x ∈ M) (i : ι) (hi : x i ≠ 0) :
    Pi.single i 1 ∈ M := by
  obtain ⟨g,a,b,c,_,hb,hc,hg⟩ := exists_scale hz i
  have hp : g ∈ parabolic ι F := by
    refine ⟨b,hb,?_⟩
    unfold e
    rw [hg]
    ext <;> simp
  have he : (g.val (mid x)).2.1 - x = ((c - 1) * x i) • Pi.single i 1 := by
    unfold mid
    rw [hg]
    funext j
    by_cases h : j = i
    · simp [h, sub_mul]
    simp [h]
  have hm := M.sub_mem (middle_mem M stable g hp hx) hx
  rw [he] at hm
  have h := M.smul_mem ((c - 1) * x i)⁻¹ hm
  rwa [inv_smul_smul₀ (mul_ne_zero (sub_ne_zero.mpr hc) hi)] at h

include hz stable in
theorem swap_coordinate {i : ι} (hi : Pi.single i 1 ∈ M) (j : ι) :
    Pi.single j 1 ∈ M := by
  obtain ⟨g,a,b,_,hb,hg⟩ := exists_swap hz i j
  have hp : g ∈ parabolic ι F := by
    refine ⟨b,hb,?_⟩
    unfold e
    rw [hg]
    ext <;> simp
  have he : (g.val (mid (Pi.single i 1))).2.1 = Pi.single j 1 := by
    unfold mid
    rw [hg]
    funext k
    have hk : Equiv.swap i j k = i ↔ k = j := by
      simpa using ((Equiv.swap i j).injective.eq_iff (a := k) (b := j))
    simp [Pi.single_apply, hk]
  exact he ▸ middle_mem M stable g hp hi

end

include hz stable in
theorem irreducible {x : ι → F} (hx : x ∈ M) (hn : x ≠ 0) :
    M = ⊤ := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have he := coordinate M stable hz hx i hi
  apply top_unique
  intro y _
  have hy : y = ∑ j, y j • Pi.single j (1 : F) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ h
      simp [Ne.symm h]
    simp
  rw [hy]
  exact M.sum_mem fun j _ => M.smul_mem _ (swap_coordinate M stable hz he j)

end GI.Height.OuterBudget.Unitary.Levi
