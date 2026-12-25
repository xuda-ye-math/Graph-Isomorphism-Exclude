module

public import GITheory.Group.Height.Outer.Order.Exceptional
public import GITheory.Group.Height.Outer.Order.Symplectic
public import GITheory.Group.Height.Outer.Orthogonal.Odd.Projective
public import GITheory.Group.Height.Outer.Orthogonal.Cover.Projective
public import GITheory.Group.Height.Proper.Orthogonal

@[expose] public section

/-!
# Reduction to a large nondegenerate orthogonal complement

A singular polar form gives a symplectic group apart from two binary
parameters. In dimensions at most six a matrix count and a uniform
generator bound control the full automorphism group for every field.
-/

namespace GI.Simple

open GI.Orthogonal GI.Height.OuterBudget.Quad

universe u v

variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T] {d : ℕ}

set_option exponentiation.threshold 258 in
theorem ProjectiveOrthogonal.aut_power (h : ProjectiveOrthogonal.{u,v} T) :
    Nat.card (MulAut T) ≤ Nat.card T ^ (2+2*128) := by
  rcases h.root_or_paired with hr|hp
  · exact hr.aut_power
  exact hp.aut_power.trans (Nat.pow_le_pow_right Nat.card_pos (by decide : 68 ≤ (2+2*128)))

set_option exponentiation.threshold 258 in
theorem orthogonal_low_rank {F V : Type v} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [Finite V] {Q : QuadraticForm F V} (hQ : Q.radical = ⊥)
    (hn : 3 ≤ Module.finrank F V) (hs : Module.finrank F V ≤ 6)
    (e : (omegaGroup Q ⧸ Subgroup.center (omegaGroup Q)) ≃* T)
    (hd : EmbedsSym d T) : Nat.card (Outer T) ≤ d^(72*(2+2*128)) := by
  let _ : Finite (omegaGroup Q) := Finite.of_injective (fun g : omegaGroup Q => g.val.toFun)
    (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))
  let _ := Module.Finite.of_finite (R := F) (M := V)
  let p := e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center (omegaGroup Q)))
  have hp : Function.Surjective p := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hk : p.ker ≤ Subgroup.center (omegaGroup Q) := by
    intro g hg
    exact (QuotientGroup.eq_one_iff g).mp
      (e.injective ((show e _ = 1 from hg).trans (map_one e).symm))
  have hf : Nat.card F ≤ d^2 := (field_size hQ hn le_rfl p hp hk hd).trans
    (by rw [pow_two]; exact Nat.mul_le_mul_right _ hd.two_le)
  have ho := linear_order (fun g : omegaGroup Q => g.val.toLinearMap)
    (LinearEquiv.toLinearMap_injective.comp Subtype.val_injective) p hp
  rw [Module.natCard_eq_pow_finrank (K := F) (V := V),← pow_mul] at ho
  have h : ProjectiveOrthogonal.{u,v} T :=
    ⟨F,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,Q,hQ,hn,⟨e⟩⟩
  rw [pow_mul]
  refine (outer_card_le_aut T).trans (h.aut_power.trans (Nat.pow_le_pow_left (ho.trans ?_) _))
  refine (Nat.pow_le_pow_right Nat.card_pos (Nat.mul_le_mul hs hs)).trans ?_
  exact (Nat.pow_le_pow_left hf _).trans_eq (by rw [← pow_mul])

private theorem widen {a b : ℕ} (hd : EmbedsSym d T) (h : Nat.card (Outer T) ≤ d^a) (hab : a ≤ b) :
    Nat.card (Outer T) ≤ d^b :=
  h.trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) hd.two_le) hab)

theorem ProjectiveOrthogonal.bound_or_cover [Group.IsPerfect T]
    (h : ProjectiveOrthogonal.{u,v} T) (hd : EmbedsSym d T) :
    Nat.card (Outer T) ≤ d^(72*(2+2*128)) ∨
      ∃ (F Z : Type v) (_ : Field F) (_ : AddCommGroup Z) (_ : Module F Z)
        (_ : Finite F) (_ : Finite Z) (R : QuadraticForm F Z) (q : Omega R →* T),
        Regular R ∧ 5 ≤ Module.finrank F Z ∧ Function.Surjective q ∧ q.ker ≤ Subgroup.center (Omega R) := by
  obtain ⟨F,V,_,_,_,_,_,Q,hQ,hn,⟨e⟩⟩ := h
  by_cases hs : Module.finrank F V ≤ 6
  · exact Or.inl (orthogonal_low_rank hQ hn hs e hd)
  by_cases hb : Q.polarBilin.Nondegenerate
  · obtain ⟨Z,_,_,_,R,q,hr,he,hq,hk⟩ := cover Q hQ hn hb e
    have hreg : Regular R := ⟨hr,by omega,Or.inr (by omega),by omega⟩
    exact Or.inr ⟨F,Z,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      R,q,hreg,by omega,hq,hk.le⟩
  obtain ⟨hc,ho⟩ := OddSpace.singular hQ hb
  rcases odd_characteristic_two Q hQ hn hc ho e with ⟨_,hn',_⟩|hw
  · exact (hs (hn'.trans (by decide))).elim
  exact Or.inl (widen hd (hw.outer hd) (by decide))

end GI.Simple
