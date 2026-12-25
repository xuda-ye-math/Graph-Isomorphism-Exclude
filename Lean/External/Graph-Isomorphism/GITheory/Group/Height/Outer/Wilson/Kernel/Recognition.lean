module

public import GITheory.Group.Height.Outer.Wilson.Kernel.Fixed
public import GITheory.Group.Height.Outer.Geck.Torus.Permutation

@[expose] public section

/-!
# Root permutations from the torus and its two unipotent subgroups

Transport a nonidentity root element. Its torus stabilizer is contained
in a root character kernel by the fixed-point theorem. Repeat with the
inverse automorphism. Incomparability of the kernels on each side gives
equality, and the fixed-point description then identifies the image.
-/

namespace GI.Wilson.RootData

open GI.Height.OuterBudget.Opposite GI.Geck.Bruhat

variable {G I F : Type*} [Group G] [Finite G] [Field F] [LinearOrder I] [Finite I]
    {H U V : Subgroup G} {X : I → Subgroup G} {τ : F ≃+* F} {w : RootData H X τ}
    {P : I → Prop} {A : Subgroup (MulAut G)}

namespace Side

variable (c : w.Side P U) (hu : ∀ a : A, U.map a.val.toMonoidHom = U)
    (ht : ∀ a : A, H.map a.val.toMonoidHom = H)

include c hu ht

private theorem kernel_le (a : A) {i : I} (hi : P i) :
    ∃ j, P j ∧ ∀ h : H, w.χ i h = 1 → w.χ j (restrict A H ht a h) = 1 := by
  have hm : a.val (w.x i 1 0) ∈ U :=
    (hu a).le (Subgroup.mem_map_of_mem a.val.toMonoidHom (c.le hi (w.x_mem i 1 0)))
  have hn : a.val (w.x i 1 0) ≠ 1 :=
    fun he => w.one_ne i (a.val.injective (he.trans a.val.map_one.symm))
  obtain ⟨j,hj,hk⟩ := c.stabilizer hm hn
  refine ⟨j,hj,fun h hh => hk _ ?_⟩
  have he := congrArg a.val ((w.fixes_one_iff i h).mpr hh)
  rw [map_mul,map_mul,map_inv] at he
  exact he

theorem kernel_iff (a : A) {i : I} (hi : P i) :
    ∃ j, P j ∧ ∀ h : H, w.χ i h = 1 ↔ w.χ j (restrict A H ht a h) = 1 := by
  obtain ⟨j,hj,htj⟩ := c.kernel_le hu ht a hi
  obtain ⟨k,hk,htk⟩ := c.kernel_le hu ht a⁻¹ hj
  have hl (h : H) (hh : w.χ j (restrict A H ht a h) = 1) : w.χ k h = 1 := by
    have he := htk _ hh
    rwa [map_inv,MulAut.inv_apply,MulEquiv.symm_apply_apply] at he
  have he : i = k := by
    by_contra hn
    obtain ⟨h,hi',hk'⟩ := c.sep i k hi hk hn
    exact hk' (hl h (htj h hi'))
  subst k
  exact ⟨j,hj,fun h => ⟨htj h,hl h⟩⟩

theorem permutes (a : A) {i : I} (hi : P i) :
    ∃ j, P j ∧ (X i).map a.val.toMonoidHom = X j := by
  obtain ⟨j,hj,hk⟩ := c.kernel_iff hu ht a hi
  have hm (u : G) (hm : u ∈ U) : a.val u ∈ X j ↔ u ∈ X i := by
    have hv : a.val u ∈ U :=
      (hu a).le (Subgroup.mem_map_of_mem a.val.toMonoidHom hm)
    rw [c.fixed_iff hj hv,c.fixed_iff hi hm]
    constructor
    · intro hf h hh
      apply a.val.injective
      rw [map_mul,map_mul,map_inv]
      exact hf _ ((hk h).mp hh)
    intro hf k he
    obtain ⟨h,rfl⟩ := (restrict A H ht a).surjective k
    have he' := congrArg a.val (hf h ((hk h).mpr he))
    rw [map_mul,map_mul,map_inv] at he'
    exact he'
  refine ⟨j,hj,?_⟩
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (hm v (c.le hi hv)).mpr hv
  intro hv
  obtain ⟨v,hv',rfl⟩ := (hu a).ge (c.le hj hv)
  exact ⟨v,(hm v hv').mp hv,rfl⟩

end Side

theorem permutes_of_sides (w : RootData H X τ) (P : I → Prop)
    (cu : w.Side P U) (cv : w.Side (fun i => ¬ P i) V)
    (hu : ∀ a : A, U.map a.val.toMonoidHom = U)
    (hv : ∀ a : A, V.map a.val.toMonoidHom = V)
    (ht : ∀ a : A, H.map a.val.toMonoidHom = H) : PermutesRoots A X := by
  intro a i
  by_cases hi : P i
  · obtain ⟨j,_,hj⟩ := cu.permutes hu ht a hi
    exact ⟨j,hj⟩
  obtain ⟨j,_,hj⟩ := cv.permutes hv ht a hi
  exact ⟨j,hj⟩

end GI.Wilson.RootData
