module

public import GITheory.LogSquared.Classical.StepMap
public import GITheory.LogSquared.Classical.Markers

@[expose] public section

/-!
# The descent invariant

At rank j the current group maps into the original group G. The
target action is always defined on G. Each step marks at most four
vectors. A terminal basis needs at most nineteen additional marks.
-/

namespace GI.LogSquared.Classical.Twist.Data
open TensorProduct Module
universe u

variable {K : Type u} [Field K] {G H : Type*} [Group G] [Group H]
    {X : Type*} [AddCommGroup X] [Module K X]
    (A : Type*) [MulAction G A] (ι : H →* G) (ρ : H →* (X ≃ₗ[K] X))

def Track (ℓ q a j t : ℕ) : Prop :=
  a*t + 16 ≤ j ∧ q^(j*t) ≤ (finrank K X)^4 ∧
  ∃ (U Z : Type) (_ : AddCommGroup U) (_ : AddCommGroup Z) (_ : Fintype U)
    (_ : MulAction G U) (W : Type u) (_ : AddCommGroup W) (_ : Module K W)
    (_ : FiniteDimensional K W) (σ : G →* (W ≃ₗ[K] W)),
    Nonempty (Factors U Z ℓ σ) ∧ Marked G A U (2*t) ∧
    ∃ (n : ℕ) (v : Fin n → A) (φ : X →ₗ[K] W),
      n ≤ 4*t + 19 ∧ φ ≠ 0 ∧
      ∀ g, (∀ i, ι g • v i = v i) → ∀ x, φ (ρ g x) = σ (ι g) (φ x)

def trivialFactor (G : Type*) [Group G] (K : Type*) [Field K] (ℓ : ℕ) :
    Factors Unit Unit ℓ (1 : G →* (K ≃ₗ[K] K)) where
  form := ⟨0,1,fun _ h => (h (Subsingleton.elim ..)).elim⟩
  op _ := 1
  shift _ := AddEquiv.refl _
  action _ _ := Subsingleton.elim ..
  exponent _ := Subsingleton.elim ..
  matrix := by intro z w x; simp [phase]
  size := by rw [Fintype.card_unique,Module.finrank_self,one_pow]
  realizes _ _ _ := rfl

theorem Track.stop [Nontrivial X] [FiniteDimensional K X] {ℓ q a j n : ℕ}
    (hj : 16 ≤ j) (hn : n ≤ 19) (v : Fin n → A)
    (h : ∀ g, (∀ i, ι g • v i = v i) → ρ g = 1) : Track A ι ρ ℓ q a j 0 := by
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  obtain ⟨f,hf⟩ := Projective.exists_dual_ne_zero K hx
  refine ⟨by omega,?_,Unit,Unit,inferInstance,inferInstance,inferInstance,inferInstance,
    K,inferInstance,inferInstance,inferInstance,1,⟨trivialFactor G K ℓ⟩,?_,n,v,f,by omega,?_,?_⟩
  · rw [Nat.mul_zero,pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (finrank_pos (R := K) (M := X)).ne')
  · exact fun _ => ⟨Fin.elim0,fun _ _ => Subsingleton.elim ..⟩
  · exact fun e => hf (DFunLike.congr_fun e x)
  intro g hg y
  rw [h g hg]
  rfl

theorem step_size {q a j t d v w : ℕ} (hq : 0 < q) (ha : a ≤ 4)
    (hr : a*t + 16 ≤ j) (hd : q^j ≤ v^2) (hc : v*w ≤ d) (hw : q^(j*t) ≤ w^4) :
    q^((j+a)*(t+1)) ≤ d^4 := by
  have he : (j+a)*(t+1) ≤ j*2 + j*t := by nlinarith
  calc
    _ ≤ q^(j*2+j*t) := Nat.pow_le_pow_right hq he
    _ = (q^j)^2 * q^(j*t) := by rw [pow_add,pow_mul]
    _ ≤ (v^2)^2 * w^4 := Nat.mul_le_mul (Nat.pow_le_pow_left hd _) hw
    _ = (v*w)^4 := by rw [mul_pow,← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left hc _

end GI.LogSquared.Classical.Twist.Data
