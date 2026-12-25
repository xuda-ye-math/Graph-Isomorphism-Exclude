module

public import GITheory.Group.Height.Proper.Paired
public import GITheory.Group.Orthogonal.Projective

@[expose] public section

/-!
# A small root or paired blocks for derived orthogonal groups

The low-dimensional case needs just one hyperbolic plane. Pullback
preserves the centrality of the kernel, so the shear argument supplies
a square-scaled additive root in every characteristic above order three.
-/

namespace GI.Orthogonal

open ClassicalGroup Module Simple
universe u v
variable {F V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [Finite V] {Q : QuadraticForm F V} {T : Type u} [Group T]

theorem root_or_paired (hQ : Q.radical = ⊥) (hn : 3 ≤ finrank F V)
    {K : Subgroup (V ≃ₗ[F] V)} (hK : ⁅group Q,group Q⁆ ≤ K)
    (p : K →* T) (hp : Function.Surjective p) (hk : p.ker ≤ Subgroup.center K) :
    BoundedRoot.{u,v} T 128 ∨ PairedLinear.{u,v} T 4 := by
  by_cases hn' : 5 ≤ finrank F V
  · obtain ⟨k,_,Z,_,_,_,R,e,_,_,ht,he⟩ := paired hQ hn'
    obtain ⟨L,q,hl,hq,hc⟩ := pullback e he hK p hp hk
    let _ := Module.Finite.of_finite (R := F) (M := Z)
    have hz : Nat.card Z ≤ (Nat.card F ^ k)^4 := by
      rw [natCard_eq_pow_finrank (K := F),← pow_mul]
      apply Nat.pow_le_pow_right Nat.card_pos
      have := NeZero.ne k
      omega
    exact (contains_orthogonal R).derived_bound hl q hq hc hz
  left
  let _ : Finite K := Finite.of_injective (fun g : K => g.val.toFun)
    (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))
  let _ := Module.Finite.of_finite (R := F) (M := V)
  have ho := linear_order (fun g : K => g.val.toLinearMap)
    (LinearEquiv.toLinearMap_injective.comp Subtype.val_injective) p hp
  rw [natCard_eq_pow_finrank (K := F) (V := V),← pow_mul] at ho
  have hsmall : Nat.card T ≤ Nat.card F^16 :=
    ho.trans (Nat.pow_le_pow_right Nat.card_pos
      (Nat.mul_le_mul (show finrank F V ≤ 4 by omega) (show finrank F V ≤ 4 by omega)))
  by_cases hf : 4 ≤ Nat.card F
  · obtain ⟨P⟩ := plane hQ hn
    have ht := P.dimension
    let _ := Module.Finite.of_finite (R := F) (M := P.rest)
    have hnt : Nontrivial P.rest := Module.finrank_pos_iff.mp (by omega : 0 < finrank F P.rest)
    obtain ⟨v,hv⟩ := exists_ne (0 : P.rest)
    obtain ⟨L,q,hl,_,hc⟩ := pullback (B := form P.tail) P.coords P.value hK p hp hk
    exact BoundedRoot.of_field (power hf hv hl q hc)
      (hsmall.trans (Nat.pow_le_pow_right Nat.card_pos (by decide)))
  exact BoundedRoot.of_small (hsmall.trans ((Nat.pow_le_pow_left
    (show Nat.card F ≤ 3 by omega) _).trans (by decide)))

end GI.Orthogonal

namespace GI.Simple

universe u v
variable {T : Type u} [Group T]

theorem ProjectiveOrthogonal.root_or_paired (h : ProjectiveOrthogonal.{u,v} T) :
    BoundedRoot.{u,v} T 128 ∨ PairedLinear.{u,v} T 4 := by
  obtain ⟨F,V,_,_,_,_,_,Q,hQ,hn,⟨e⟩⟩ := h
  let p := QuotientGroup.mk' (Subgroup.center (Orthogonal.omegaGroup Q))
  apply Orthogonal.root_or_paired hQ hn le_rfl (e.toMonoidHom.comp p)
    (e.surjective.comp (QuotientGroup.mk'_surjective _))
  intro g hg
  exact (QuotientGroup.eq_one_iff g).mp
    (e.injective ((show e (p g) = 1 from hg).trans (map_one e).symm))

end GI.Simple
