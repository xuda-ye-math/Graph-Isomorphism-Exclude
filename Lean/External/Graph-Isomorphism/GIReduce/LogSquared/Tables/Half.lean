module

public import GIReduce.LogSquared.Tables.FamilyTest

@[expose] public section

/-!
# Restricting the point stabilizer to a hyperbolic Levi

The proof may choose its coordinates and its Levi homomorphism.
The algorithm only enumerates tuples in the given vector action.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Residual
open Module GI.Tables GI.LogSquared.Polar
variable {F T V : Type} [Field F] [Group T] [AddCommGroup V] [Module F V]
    {n m k B E r l t : ℕ}
    (ρ : T →* V ≃ₗ[F] V)
open Matrix
open scoped MatrixGroups
variable [Finite F] [FiniteDimensional F V] [DecidableEq V] [Finite T]
    (τ : RightAction T (Fin n)) (i : Fin n)

def Halves : Prop :=
  ∃ l : ℕ, 2*l ≤ finrank F V ∧ finrank F V ≤ 2*l+2 ∧
    ∃ φ : SL(l,F) →* T, ∀ k ≤ l, ∀ D : Dense.Block F l k,
      Linear.Supports ((τ.comap φ).stabilizer i) D →
      4 ≤ k → n < Nat.card F^(k.choose 2) → Family ρ τ i k

variable (P : Pairing ρ) (hf : Function.Injective ρ) (hm : 9 ≤ finrank F V)
    (hw : (Nat.card F^finrank F V)^2 ≤ B) (hn : B < n) (hr : 40008 ≤ r)
    (hh : Halves ρ τ i)

include P hf hm hw hn hr hh in
theorem witness :
    ∃ xs : List V, xs.length ≤ finrank F V ∧ Good τ i (aux ρ) xs B (n^r) := by
  obtain ⟨l,hl,hl',φ,ha⟩ := hh
  obtain ⟨k,hk,D,hd,hc⟩ := Linear.core_exists (τ.comap φ) i
  have hv : Nat.card F^finrank F V ≤ n :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (hw.trans hn.le)
  have hs : Scale (Nat.card F) (finrank F V) n k l ((τ.comap φ).stabilizer i).index :=
    ⟨Nat.card_pos,hv,(Service.stab_bound _ _).trans_eq (Nat.card_fin _),hk,hl,hl',hc⟩
  exact adequate ρ τ i P hf hs hw hr hm (ha k hk D hd)

def solve (D : Listing T) (u : Listing V) (m : ℕ) (hd : finrank F V = m) (P : Nonempty (Pairing ρ)) (hf : Function.Injective ρ)
    (hm : 9 ≤ finrank F V) (hw : (Nat.card F^finrank F V)^2 ≤ B)
    (hn : B < n) (hr : 40008 ≤ r) (hh : Halves ρ τ i) :
    Refinement τ i B (n^r) := by
  let _ : Finite V := Module.finite_of_finite F
  have hb : Nat.card V ≤ B := by
    rw [Dense.linear_size F]
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hw
  refine search D τ i (aux ρ) (m := m) hb u ?_
  obtain ⟨p⟩ := P
  rw [← hd]
  exact witness ρ τ i p hf hm hw hn hr hh

end GI.LogSquared.Star.Residual
