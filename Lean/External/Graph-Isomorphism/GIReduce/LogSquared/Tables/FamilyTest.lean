module

public import GIReduce.LogSquared.Tables.Mark
public import GITheory.LogSquared.Polar.Threshold

@[expose] public section

/-!
# From supported products to a tuple that passes both tests
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Residual
open Module GI.Tables GI.LogSquared.Polar
variable {F T V : Type} [Field F] [Group T] [AddCommGroup V] [Module F V]
    {n m k B E r l t : ℕ}
    (ρ : T →* V ≃ₗ[F] V)

variable (τ : RightAction T (Fin n)) (i : Fin n)

def Family (k : ℕ) : Prop :=
  ∃ U : Submodule F V, finrank F V - finrank F U ≤ 2*k ∧
    ∃ (Y : Type) (f : Y → T), Function.Injective f ∧ Nat.card F^(4*k.choose 2) ≤ Nat.card Y ∧
      (∀ y, f y ∈ τ.stabilizer i) ∧ ∀ y, ∀ x ∈ U, ρ (f y) x = x

variable [Finite F] [FiniteDimensional F V] [DecidableEq V] [Finite T]
    (P : Pairing ρ) (hf : Function.Injective ρ)
    (hs : Scale (Nat.card F) (finrank F V) n k l t)
    (hw : (Nat.card F^finrank F V)^2 ≤ B) (hr : 40008 ≤ r)

include P hf hs hw hr

theorem sufficient (hd : Family ρ τ i k) :
    ∃ xs : List V, xs.length ≤ finrank F V ∧ Good τ i (aux ρ) xs B (n^r) := by
  obtain ⟨U,hu,Y,f,hi,hy,ht,hx⟩ := hd
  obtain ⟨xs,hl,he⟩ := mark ρ U
  have hfix : Fixes ρ (fixed (aux ρ) xs).group U := fun g hg => (he g).mp hg
  refine ⟨xs,hl,good_of_product τ i (aux ρ) xs f hi (fun y => (he _).mpr (hx y)) ht ?_ ?_⟩
  · exact (upper P hf (2*k) hfix hu).trans (hs.fixer.trans (Nat.mul_le_mul hw hy))
  exact (Polar.order P hf).trans ((hs.large_budget hr).trans (Nat.mul_le_mul_left _ hy))

theorem short (h : Nat.card F^(k.choose 2) ≤ n) :
    ∃ xs : List V, xs.length ≤ finrank F V ∧ Good τ i (aux ρ) xs B (n^r) := by
  obtain ⟨xs,hl,he⟩ := mark ρ (⊤ : Submodule F V)
  have hfix : Fixes ρ (fixed (aux ρ) xs).group ⊤ := fun g hg => (he g).mp hg
  refine ⟨xs,hl,good_of_count τ i (aux ρ) xs 1 Nat.card_pos ?_ ?_⟩
  · rw [Polar.trivial hf hfix,Subgroup.card_bot,mul_one]
    exact (Nat.one_le_pow _ _ (pow_pos Nat.card_pos _)).trans hw
  rw [mul_one]
  exact (Polar.order P hf).trans (hs.small_budget hr h)

theorem adequate (hm : 9 ≤ finrank F V)
    (h : 4 ≤ k → n < Nat.card F^(k.choose 2) → Family ρ τ i k) :
    ∃ xs : List V, xs.length ≤ finrank F V ∧ Good τ i (aux ρ) xs B (n^r) := by
  rcases le_or_gt (Nat.card F^(k.choose 2)) n with ha | ha
  · exact short ρ τ i P hf hs hw hr ha
  exact sufficient ρ τ i P hf hs hw hr (h (hs.enough hm ha) ha)

end GI.LogSquared.Star.Residual
