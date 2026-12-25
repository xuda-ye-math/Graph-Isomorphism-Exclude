module

public import GITheory.LogSquared.Classical.GraphLine
public import Mathlib.GroupTheory.IsPerfect

@[expose] public section

/-!
# From a stable line to a permuted basis

A fixed vector has no coordinates of nontrivial weight. The group
preserves its line and is perfect, so acts on that line trivially.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module

variable {U Z K W : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K]
    [AddCommGroup W] [Module K W] (D : Data U Z K)
    (C : (U × U) → (W ≃ₗ[K] W)) (e : U ≃+ U)

theorem fixed_line [Fintype U] [FiniteDimensional K W] (ha : D.doubled.Acts C)
    (hd : Fintype.card U = finrank K W) {v : W} (hn : v ≠ 0) (hf : Fixed C e v)
    {x : W} (hx : Fixed C e x) : ∃ a : K, x = a • v := by
  classical
  let b := basisOfLinearIndependentOfCardEqFinrank' _
    (D.translate_independent C e ha hn hf) hd
  have hb (z : U) : b z = C (z,0) v := by
    simp [b]
  have he (z w : U) : C (w,e w) (b z) = D.weight z w • b z := by
    rw [hb,D.translate_eigen C e ha hf]
  have hz (z : U) (h : z ≠ 0) : b.repr x z = 0 := by
    obtain ⟨w,hw⟩ := D.detect z h
    have hu : D.weight z w ≠ 1 := fun h => hw (Units.ext h)
    have eq : (b.coord z).comp (C (w,e w)).toLinearMap = D.weight z w • b.coord z := by
      apply b.ext
      intro i
      rw [LinearMap.comp_apply,LinearEquiv.coe_coe,he,map_smul,LinearMap.smul_apply]
      by_cases hi : i = z
      · rw [hi]
      simp [Ne.symm hi]
    have t := DFunLike.congr_fun eq x
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,hx,LinearMap.smul_apply,smul_eq_mul] at t
    exact (mul_eq_zero.mp (show (D.weight z w - 1) * b.coord z x = 0 by
      rw [sub_mul,one_mul,t.symm,sub_self])).resolve_left (sub_ne_zero.mpr hu)
  refine ⟨b.repr x 0,?_⟩
  have h0 : b 0 = v := by simpa only [hb,map_zero] using hf 0
  have eq := b.sum_repr x
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0) (fun z _ h => by
    rw [hz z h,zero_smul]),h0] at eq
  exact eq.symm

variable {G : Type*} [Group G] [Group.IsPerfect G]

theorem stable_vector (ρ : G →* (W ≃ₗ[K] W)) {v : W} (hn : v ≠ 0)
    (hs : ∀ g, ∃ a : K, ρ g v = a • v) : ∀ g, ρ g v = v := by
  choose a ha using hs
  have hne (g : G) : a g ≠ 0 := by
    intro h
    apply hn
    apply (ρ g).injective
    rw [ha,h,zero_smul,map_zero]
  let χ : G →* Kˣ :=
    { toFun := fun g => Units.mk0 (a g) (hne g)
      map_one' := by
        apply Units.ext
        change a 1 = 1
        apply smul_left_injective K hn
        dsimp only
        rw [← ha,map_one,one_smul]
        rfl
      map_mul' := by
        intro g h
        apply Units.ext
        change a (g*h) = a g * a h
        apply smul_left_injective K hn
        dsimp only
        rw [← ha,map_mul,mul_apply_eq_comp,ha h,map_smul,ha g,smul_smul,mul_comm] }
  intro g
  have hg : χ g = 1 := Group.Abelianization.commutator_le_ker χ (Group.IsPerfect.mem_commutator)
  have eq : a g = 1 := congrArg Units.val hg
  rw [ha,eq,one_smul]

end GI.LogSquared.Classical.Twist.Data
