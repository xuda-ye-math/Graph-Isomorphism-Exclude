module

public import GITheory.Group.Orthogonal.Index
public import GITheory.Group.Orthogonal.Large

@[expose] public section

/-!
# Projective derived orthogonal groups

The degree bound over the first plane handles the groups of
dimensions three and four. From dimension five up the paired blocks
suffice. No assumption on the sign or characteristic is made.
-/

namespace GI.Orthogonal

open Module
universe u v
variable {F V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
  [Finite V] {Q : QuadraticForm F V} {T : Type u} [Group T] [Finite T]
  [Nontrivial T] {d : ℕ}

theorem field_size (hQ : Q.radical = ⊥) (hn : 3 ≤ finrank F V)
    {K : Subgroup (V ≃ₗ[F] V)} (hK : ⁅group Q,group Q⁆ ≤ K)
    (p : K →* T) (hp : Function.Surjective p) (hk : p.ker ≤ Subgroup.center K)
    (hd : EmbedsSym d T) : Nat.card F ≤ 2*d := by
  obtain ⟨P⟩ := plane hQ hn
  have ht := P.dimension
  let _ := Module.Finite.of_finite (R := F) (M := P.rest)
  have hnt : Nontrivial P.rest := Module.finrank_pos_iff.mp (by omega : 0 < finrank F P.rest)
  obtain ⟨v,hv⟩ := exists_ne (0 : P.rest)
  obtain ⟨L,q,hl,_,hc⟩ := pullback (B := form P.tail) P.coords P.value hK p hp hk
  exact degree hv hl q hc hd

theorem alternative (hQ : Q.radical = ⊥) (hn : 3 ≤ finrank F V)
    {K : Subgroup (V ≃ₗ[F] V)} (hK : ⁅group Q,group Q⁆ ≤ K)
    (p : K →* T) (hp : Function.Surjective p) (hk : p.ker ≤ Subgroup.center K)
    (hd : EmbedsSym d T) :
    Nat.card T ≤ d ^ 128 ∨ Simple.PairedLinear.{u,v} T 4 := by
  by_cases h : 5 ≤ finrank F V
  · exact large hQ h hK p hp hk hd
  have hf := field_size hQ hn hK p hp hk hd
  have hf' : Nat.card F ≤ d^2 := hf.trans (by
    rw [pow_two]; exact Nat.mul_le_mul_right _ hd.two_le)
  let _ : Finite K := Finite.of_injective (fun g : K => g.val.toFun)
    (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))
  let _ := Module.Finite.of_finite (R := F) (M := V)
  have ho := Simple.linear_order (fun g : K => g.val.toLinearMap)
    (LinearEquiv.toLinearMap_injective.comp Subtype.val_injective) p hp
  rw [natCard_eq_pow_finrank (K := F) (V := V),← pow_mul] at ho
  refine Or.inl (ho.trans ((Nat.pow_le_pow_left hf' _).trans ?_))
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by have := hd.two_le; omega)
  have := Nat.mul_le_mul (by omega : finrank F V ≤ 4) (by omega : finrank F V ≤ 4)
  omega

/-- The derived subgroup of the entire quadratic isometry group. -/
abbrev omegaGroup (Q : QuadraticForm F V) : Subgroup (V ≃ₗ[F] V) :=
  ⁅group Q,group Q⁆

end GI.Orthogonal

namespace GI.Simple

universe u v
variable {T : Type u} [Group T] [Finite T] {d : ℕ}

def ProjectiveOrthogonal (T : Type u) [Group T] : Prop :=
  ∃ (F V : Type v) (_ : Field F) (_ : AddCommGroup V) (_ : Module F V)
    (_ : Finite F) (_ : Finite V) (Q : QuadraticForm F V),
    Q.radical = ⊥ ∧ 3 ≤ Module.finrank F V ∧
      Nonempty ((Orthogonal.omegaGroup Q ⧸ Subgroup.center (Orthogonal.omegaGroup Q)) ≃* T)

theorem ProjectiveOrthogonal.alternative [Nontrivial T] (h : ProjectiveOrthogonal.{u,v} T)
    (hd : EmbedsSym d T) : Nat.card T ≤ d ^ 128 ∨ PairedLinear.{u,v} T 4 := by
  obtain ⟨F,V,_,_,_,_,_,Q,hQ,hn,⟨e⟩⟩ := h
  let p := QuotientGroup.mk' (Subgroup.center (Orthogonal.omegaGroup Q))
  apply Orthogonal.alternative hQ hn le_rfl (e.toMonoidHom.comp p)
    (e.surjective.comp (QuotientGroup.mk'_surjective _)) _ hd
  intro g hg
  exact (QuotientGroup.eq_one_iff g).mp
    (e.injective ((show e (p g) = 1 from hg).trans (map_one e).symm))

theorem ProjectiveOrthogonal.small_aut [IsSimpleGroup T] (h : ProjectiveOrthogonal.{u,v} T)
    (hd : EmbedsSym d T) : Nat.card (MulAut T) ≤ (Scales.mk d).P ^ 17408 := by
  rw [← show ClassicalGroup.exponent 4 = 17408 by decide]
  rcases h.alternative hd with ho|hw
  · have hp : 0 < (Scales.mk d).P := by unfold Scales.P; positivity
    exact (aut_polynomial ho).trans (Nat.pow_le_pow_right hp
      (show 128^2 ≤ ClassicalGroup.exponent 4 by decide))
  exact hw.small_aut hd

end GI.Simple
