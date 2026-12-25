module

public import GITheory.Group.Orthogonal.Coordinates

@[expose] public section

/-!
# Orthogonal groups in dimension at least five

The field, vector space, quadratic form and central quotient may all
be arbitrary. In particular the form is not assumed to have a
chosen sign, Witt basis or even a nonsingular polar form.
-/

namespace GI.Orthogonal

open ClassicalGroup Module
universe u v
variable {F V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
  [Finite V] {Q : QuadraticForm F V} {T : Type u} [Group T] [Finite T]
  [Nontrivial T] {d : ℕ}

theorem large (hQ : Q.radical = ⊥) (hn : 5 ≤ finrank F V)
    {K : Subgroup (V ≃ₗ[F] V)} (hK : ⁅group Q,group Q⁆ ≤ K)
    (p : K →* T) (hp : Function.Surjective p) (hk : p.ker ≤ Subgroup.center K)
    (hd : EmbedsSym d T) :
    Nat.card T ≤ d ^ 128 ∨ Simple.PairedLinear.{u,v} T 4 := by
  obtain ⟨k,_,Z,_,_,_,R,e,_,_,ht,he⟩ := paired hQ hn
  obtain ⟨L,q,hl,hq,hc⟩ := pullback e he hK p hp hk
  let _ := Module.Finite.of_finite (R := F) (M := Z)
  have hz : Nat.card Z ≤ (Nat.card F ^ k)^4 := by
    rw [natCard_eq_pow_finrank (K := F),← pow_mul]
    apply Nat.pow_le_pow_right Nat.card_pos
    have := NeZero.ne k
    omega
  exact quadratic_image R hl q hq hc hz hd

end GI.Orthogonal
