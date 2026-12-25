module

public import GITheory.LogSquared.Classical.Minimal
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-!
# Detecting one moved central element by a joint character

The image of the difference from the identity has no nonzero fixed
point of the chosen element. Inside this image a minimal invariant
subspace for the abelian group supplies the desired common eigenvector.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module Multiplicative

variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z]
    (ρ : Multiplicative Z →* (V ≃ₗ[K] V))

theorem central_commute (z w : Multiplicative Z) (x : V) :
    ρ z (ρ w x) = ρ w (ρ z x) := by
  rw [← mul_apply_eq_comp,← map_mul,mul_comm,map_mul,mul_apply_eq_comp]

theorem difference_moved [Finite Z] (hc : (Nat.card Z : K) ≠ 0)
    (z : Multiplicative Z) {x : V} (hx : ρ z x - x ≠ 0) :
    ρ z (ρ z x - x) ≠ ρ z x - x := by
  intro h
  have e (n : ℕ) : ρ (z^n) x = x + n • (ρ z x - x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',map_mul,mul_apply_eq_comp,ih,map_add,map_nsmul,h,add_nsmul,one_smul]
      abel
  have eq := e (Nat.card Z)
  rw [show z ^ Nat.card Z = 1 from pow_card_eq_one',map_one] at eq
  change x = x + _ at eq
  have he : (Nat.card Z : K) • (ρ z x - x) = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact add_left_cancel (eq.symm.trans (add_zero x).symm)
  exact hx ((smul_eq_zero.mp he).resolve_left hc)

variable [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V]
    (A : Z → (V ≃ₗ[K] V))

omit [AddCommGroup Z] in
theorem simple_abelian (hs : Simple A) (h : ∀ u v x, A u (A v x) = A v (A u x)) (z : Z) :
    ∃ c : K, ∀ x, A z x = c • x := by
  let B : End K V := (A z).toLinearMap
  obtain ⟨c,hc⟩ := B.exists_eigenvalue
  have ht : B.eigenspace c = ⊤ := by
    apply hs _ (Module.End.hasEigenvalue_iff.mp hc)
    intro w x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    change A z x = c • x at hx
    change A z (A w x) = c • A w x
    rw [h,hx,map_smul]
  exact ⟨c,fun x => Module.End.mem_eigenspace_iff.mp (by rw [ht]; exact Submodule.mem_top)⟩

omit [IsAlgClosed K] [FiniteDimensional K V] in
theorem scalar_character (h : ∀ z, ∃ c : K, ∀ x, ρ z x = c • x) :
    ∃ χ : Multiplicative Z →* Kˣ, ∀ z x, ρ z x = (χ z : K) • x := by
  choose c hc using h
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  have ne (z) : c z ≠ 0 := by
    intro he
    apply hx
    apply (ρ z).injective
    rw [hc,he,zero_smul,map_zero]
  refine ⟨{ toFun := fun z => Units.mk0 (c z) (ne z)
            map_one' := ?_
            map_mul' := ?_ },hc⟩
  · apply Units.ext
    change c 1 = 1
    apply smul_left_injective K hx
    dsimp only
    rw [← hc,map_one,one_smul]
    rfl
  intro z w
  apply Units.ext
  change c (z*w) = c z * c w
  apply smul_left_injective K hx
  dsimp only
  rw [← hc,map_mul,mul_apply_eq_comp,hc,hc,mul_smul]

end GI.LogSquared.Classical.Twist.Data
