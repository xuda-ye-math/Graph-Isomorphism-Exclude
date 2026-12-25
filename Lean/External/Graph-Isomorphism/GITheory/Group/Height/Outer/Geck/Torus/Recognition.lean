module

public import GITheory.Group.Height.Outer.Geck.Torus.Fixed
public import GITheory.Group.Height.Outer.Geck.Torus.Permutation
public import GITheory.Group.Height.Outer.Opposite.Basic

@[expose] public section

/-!
# Recognizing root permutations from torus stabilizers

Transport the element with root parameter one and select a nonzero
coordinate of its image. This embeds the transported character kernel
in a second kernel. Performing the same test with the inverse
automorphism forces equality by incomparability of the kernels.
Their fixed points then identify the two root groups.
-/

namespace GI.Geck.Bruhat.RootWeights.Coordinates

open GI.Height.OuterBudget.Opposite

variable {G I : Type*} [Group G] {H U : Subgroup G} {X : I → Subgroup G}
    {F : I → Type*} [∀ i, Field (F i)] {w : RootWeights H X F}
    {A : Subgroup (MulAut G)} (c : w.Coordinates U)
    (hu : ∀ a : A, U.map a.val.toMonoidHom = U)
    (ht : ∀ a : A, H.map a.val.toMonoidHom = H)

include c hu ht

private theorem kernel_le (a : A) (i : I) :
    ∃ j, ∀ h : H, w.χ i h = 1 → w.χ j (restrict A H ht a h) = 1 := by
  let u : U := ⟨a.val (w.x i 1),
    (hu a).le (Subgroup.mem_map_of_mem a.val.toMonoidHom (c.le i (w.x_mem i 1)))⟩
  have hn : u ≠ 1 := by
    intro he
    exact w.x_one_ne i (a.val.injective
      ((congrArg (fun v : U => v.val) he).trans (map_one a.val).symm))
  obtain ⟨j,hj⟩ := c.exists_ne_zero hn
  refine ⟨j,fun h hh => c.stabilizer hj _ ?_⟩
  have he := congrArg a.val ((w.fixes_one_iff i h).mpr hh)
  rw [map_mul,map_mul,map_inv] at he
  exact he

theorem kernel_iff (hs : w.Separated) (a : A) (i : I) :
    ∃ j, ∀ h : H, w.χ i h = 1 ↔ w.χ j (restrict A H ht a h) = 1 := by
  obtain ⟨j,hj⟩ := c.kernel_le hu ht a i
  obtain ⟨k,hk⟩ := c.kernel_le hu ht a⁻¹ j
  have hl (h : H) (hh : w.χ j (restrict A H ht a h) = 1) : w.χ k h = 1 := by
    have he := hk _ hh
    rwa [map_inv,MulAut.inv_apply,MulEquiv.symm_apply_apply] at he
  have he : i = k := by
    by_contra hn
    obtain ⟨h,hi,hk'⟩ := hs i k hn
    exact hk' (hl h (hj h hi))
  subst k
  exact ⟨j,fun h => ⟨hj h,hl h⟩⟩

theorem permutes (hs : w.Separated) : PermutesRoots A X := by
  intro a i
  obtain ⟨j,hj⟩ := c.kernel_iff hu ht hs a i
  have hm (u : G) (hm : u ∈ U) : a.val u ∈ X j ↔ u ∈ X i := by
    have hv : a.val u ∈ U :=
      (hu a).le (Subgroup.mem_map_of_mem a.val.toMonoidHom hm)
    rw [c.fixed_iff hs j hv,c.fixed_iff hs i hm]
    constructor
    · intro hf h hh
      apply a.val.injective
      rw [map_mul,map_mul,map_inv]
      exact hf _ ((hj h).mp hh)
    intro hf k hk
    obtain ⟨h,rfl⟩ := (restrict A H ht a).surjective k
    have he := congrArg a.val (hf h ((hj h).mpr hk))
    rw [map_mul,map_mul,map_inv] at he
    exact he
  refine ⟨j,?_⟩
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (hm v (c.le i hv)).mpr hv
  intro hv
  obtain ⟨v,hv',rfl⟩ := (hu a).ge (c.le j hv)
  exact ⟨v,(hm v hv').mp hv,rfl⟩

end GI.Geck.Bruhat.RootWeights.Coordinates
