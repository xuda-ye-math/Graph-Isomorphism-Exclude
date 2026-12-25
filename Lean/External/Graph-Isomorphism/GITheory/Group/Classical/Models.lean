module

public import GITheory.Group.Classical.Forms
public import GITheory.Group.Symplectic.Remaining

@[expose] public section

/-!
# Central quotients of derived classical isometry groups

The hyperbolic part may be complemented by an arbitrary tail of
dimension at most four times the extension degree. The only small
case in the commutator argument has dimension at most eight over a
field of order at most three, so its total order is polynomial.
-/

namespace GI.ClassicalGroup

universe u v
variable {F Z : Type v} {T : Type u} [Field F] [Finite F] [AddCommGroup Z] [Module F Z]
  [Finite Z] [Group T] [Finite T] [Nontrivial T] {k d : ℕ} [NeZero k]

theorem tiny {K : Subgroup (Space (Pair k) F Z ≃ₗ[F] Space (Pair k) F Z)}
    (q : K →* T) (hq : Function.Surjective q)
    (hz : Nat.card Z ≤ (Nat.card F ^ k) ^ 4)
    (he : k ≤ 1) (hf : Nat.card F ≤ 3) (hd : EmbedsSym d T) :
    Nat.card T ≤ d ^ 128 := by
  let V := Space (Pair k) F Z
  let _ : Finite K := Finite.of_injective (fun g : K => g.val.toFun)
    (fun _ _ h => Subtype.ext (LinearEquiv.ext (congrFun h)))
  let _ := Module.Finite.of_finite (R := F) (M := V)
  have hv : Nat.card V ≤ Nat.card F ^ 8 := by
    have hk : k = 1 := le_antisymm he (Nat.pos_of_ne_zero (NeZero.ne k))
    have ht := space_bound hz
    rwa [show (Nat.card F ^ k) ^ (4+4) = Nat.card F ^ 8 by rw [hk,pow_one]] at ht
  have hl : Module.finrank F V ≤ 8 := by
    apply (Nat.pow_le_pow_iff_right (Finite.one_lt_card (α := F))).mp
    rwa [← Module.natCard_eq_pow_finrank]
  have ho := Simple.linear_order (fun g : K => g.val.toLinearMap)
    (LinearEquiv.toLinearMap_injective.comp Subtype.val_injective) q hq
  have hf' : Nat.card F ≤ d^2 := hf.trans ((show 3 ≤ 2^2 by decide).trans
    (Nat.pow_le_pow_left hd.two_le 2))
  exact ho.trans ((Nat.pow_le_pow_right (Nat.card_pos (α := V)) hl).trans
    ((Nat.pow_le_pow_left (hv.trans (Nat.pow_le_pow_left hf' _)) 8).trans_eq
      (by rw [← pow_mul,← pow_mul])))

theorem Contains.derived_image {σ : F ≃+* F}
    {G K : Subgroup (Space (Pair k) F Z ≃ₗ[F] Space (Pair k) F Z)}
    (hg : Contains σ G) (hdK : ⁅G,G⁆ ≤ K) (q : K →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center K) (hz : Nat.card Z ≤ (Nat.card F ^ k) ^ 4)
    (hd : EmbedsSym d T) :
    Nat.card T ≤ d ^ 128 ∨ Simple.PairedLinear.{u,v} T 4 := by
  by_cases hc : 2 ≤ k ∨ 4 ≤ Nat.card F
  · exact Or.inr ⟨k,inferInstance,F,Z,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,σ,K,q,fun g => hdK (hg.derived hc g),hq,hk,hz⟩
  exact Or.inl (tiny q hq hz (by omega) (by omega) hd)

theorem quadratic_image (Q : Z → F)
    {K : Subgroup (Space (Pair k) F Z ≃ₗ[F] Space (Pair k) F Z)}
    (hdK : ⁅orthogonal (Pair k) Q,orthogonal (Pair k) Q⁆ ≤ K)
    (q : K →* T) (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center K)
    (hz : Nat.card Z ≤ (Nat.card F ^ k) ^ 4) (hd : EmbedsSym d T) :
    Nat.card T ≤ d ^ 128 ∨ Simple.PairedLinear.{u,v} T 4 :=
  (contains_orthogonal Q).derived_image hdK q hq hk hz hd

theorem hermitian_image (σ : F ≃+* F) (B : Z → Z → F)
    {K : Subgroup (Space (Pair k) F Z ≃ₗ[F] Space (Pair k) F Z)}
    (hdK : ⁅unitary σ (Pair k) B,unitary σ (Pair k) B⁆ ≤ K)
    (q : K →* T) (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center K)
    (hz : Nat.card Z ≤ (Nat.card F ^ k) ^ 4) (hd : EmbedsSym d T) :
    Nat.card T ≤ d ^ 128 ∨ Simple.PairedLinear.{u,v} T 4 :=
  (contains_unitary σ B).derived_image hdK q hq hk hz hd

end GI.ClassicalGroup
