module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Separating field automorphisms modulo a subfield

This elementary form of independence of characters holds with
coefficients in a noncommutative ring. Only multiplication on the
left by elements of the distinguished subfield is used.
-/

namespace GI.Vector.Affine.Slots

variable {F B ι : Type*} [Field F] [Ring B] [Algebra F B]
  (D : Subalgebra F B) (hd : IsField D)

include hd in
theorem coefficient (σ : ι → D ≃ₐ[F] D) (hi : Function.Injective σ)
    (s : Finset ι) (k : ι) (hk : k ∈ s) (T : ι → B)
    (h : ∀ a : D, (∑ i ∈ s, (σ i a).val * T i) ∈ D) : T k ∈ D := by
  classical
  induction s using Finset.strongInductionOn generalizing T with
  | _ s ih =>
    by_cases hx : ∀ j ∈ s, j = k
    · have he := h 1
      rw [Finset.sum_eq_single_of_mem k hk,map_one,Subalgebra.coe_one,one_mul] at he
      · exact he
      · exact fun j hj hne => (hne (hx j hj)).elim
    push Not at hx
    obtain ⟨j,hj,hne⟩ := hx
    obtain ⟨b,hb⟩ : ∃ b, σ k b ≠ σ j b := by
      by_contra! he
      exact hne (hi (AlgEquiv.ext he)).symm
    let z (i : ι) : D := σ i b - σ j b
    let U (i : ι) := (z i).val * T i
    have he (a : D) : (∑ i ∈ s.erase j, (σ i a).val * U i) ∈ D := by
      have hm := D.sub_mem (h (a*b)) (D.mul_mem (σ j b).property (h a))
      rw [Finset.mul_sum,← Finset.sum_sub_distrib] at hm
      have ht (i : ι) :
          (σ i a).val * U i =
          (σ i (a*b)).val * T i - (σ j b).val * ((σ i a).val * T i) := by
        have hc : (σ i a).val * (σ j b).val = (σ j b).val * (σ i a).val :=
          congrArg Subtype.val (hd.mul_comm _ _)
        dsimp only [U,z]
        rw [← mul_assoc,Subalgebra.coe_sub,mul_sub,hc,sub_mul,map_mul,
          Subalgebra.coe_mul,mul_assoc (σ j b).val]
      rw [Finset.sum_erase_eq_sub hj]
      have hz : U j = 0 := by simp [U,z]
      rw [hz,mul_zero,sub_zero]
      simp only [ht]
      exact hm
    have hu := ih _ (Finset.erase_ssubset hj) (Finset.mem_erase.mpr ⟨hne.symm,hk⟩) U he
    obtain ⟨w,hw⟩ := hd.mul_inv_cancel (show z k ≠ 0 from sub_ne_zero.mpr hb)
    have hm := D.mul_mem w.property hu
    have h1 : w.val * (z k).val = 1 :=
      congrArg Subtype.val ((hd.mul_comm w (z k)).trans hw)
    dsimp only [U] at hm
    rwa [← mul_assoc,h1,one_mul] at hm

end GI.Vector.Affine.Slots
