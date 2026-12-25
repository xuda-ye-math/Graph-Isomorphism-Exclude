module

public import GITheory.Group.Semisimple.Rank
public import GITheory.Group.LinearRoot.Index

@[expose] public section

/-!
# A criterion for simple groups with a small linear cover

The subgroup used to grow the index and the element with a small
conjugacy class may be unrelated. In particular the subgroup need
not carry a low-rank element of its own.
-/

namespace GI.Simple

open scoped MatrixGroups
universe u v

variable {G T V F E : Type*} [Group G] [Group T] [AddCommGroup V]
  [Field F] [Module F V] [Field E] [Finite E] {r m a d : ℕ}

theorem indexPays_of_class (f : SL(2,E) →* T) {t : T}
    (h : (conjugatesOf t).ncard ≤ Nat.card E ^ a) : IndexPays f t (2*a) := by
  intro U _ hu
  rw [pow_mul]
  exact h.trans (Nat.pow_le_pow_left (LinearRoot.index_square U hu) _)

theorem aut_of_class [Finite T] [IsSimpleGroup T]
    (f : SL(2,E) →* T) (hf : f ≠ 1) {t : T} (ht : t ≠ 1)
    (h : (conjugatesOf t).ncard ≤ Nat.card E ^ a) :
    Nat.card (MulAut T) ≤ Nat.card T ^ (4+2*a) := by
  obtain ⟨s,hs,hl⟩ := LinearRoot.generators (E := E)
  exact (indexPays_of_class f h).aut ht (mt MonoidHom.range_eq_bot_iff.mp hf) hs hl.le

/-- A faithful linear action of a cover, one element of small rank
surviving the quotient and a sufficiently large rank-one image.
The extension field need not be related to the representation field. -/
def SmallLinearCover (T : Type u) [Group T] (m r : ℕ) : Prop :=
  ∃ (G F V : Type v) (E : Type) (_ : Group G) (_ : Field F) (_ : AddCommGroup V)
    (_ : Module F V) (_ : Field E) (_ : Finite F) (_ : Finite V) (_ : Finite E)
    (ρ : G →* (V ≃ₗ[F] V)) (q : G →* T) (f : SL(2,E) →* T) (x : G) (j : ℕ),
    Function.Injective ρ ∧ Function.Surjective q ∧ f ≠ 1 ∧
    Nat.card V ≤ Nat.card E ^ m ∧ q x ≠ 1 ∧ j ≤ r ∧ LowRank ρ x j

theorem LowRank.order_class [Finite F] [Finite V]
    {j : ℕ}
    (ρ : G →* (V ≃ₗ[F] V)) (hi : Function.Injective ρ)
    (q : G →* T) (hq : Function.Surjective q)
    (f : SL(2,E) →* T) (hf : f ≠ 1)
    (hv : Nat.card V ≤ Nat.card E ^ m) (x : G) (hx : q x ≠ 1)
    (hj : j ≤ r) (hl : LowRank ρ x j) :
    (conjugatesOf (q x)).ncard ≤ Nat.card E ^ (m * (2*r)) ∧
      (∀ d, EmbedsSym d T → Nat.card T ≤ (Scales.mk d).P ^ ((2*m)^2)) := by
  let _ : Finite G := Finite.of_injective (fun g => (ρ g).toFun)
    (fun _ _ he => hi (LinearEquiv.ext (congrFun he)))
  let _ : Finite T := Finite.of_surjective q hq
  let _ : Nontrivial T := ⟨q x,1,hx⟩
  constructor
  · rw [pow_mul]
    exact (hl.quotient hi q hq).trans ((Nat.pow_le_pow_left hv _).trans
      (Nat.pow_le_pow_right (pow_pos Nat.card_pos _) (by omega)))
  · intro d hd
    exact linear_root hd (LinearRoot.power_of_ne f hf) (by decide) hd.two_le
      _ (LinearEquiv.toLinearMap_injective.comp hi) q hq hv

theorem SmallLinearCover.small_aut [Finite T] [IsSimpleGroup T]
    (h : SmallLinearCover.{_,v} T m r) (hd : EmbedsSym d T) :
    Nat.card (MulAut T) ≤ (Scales.mk d).P ^ ((2*m)^2 * (4+2*(m*(2*r)))) := by
  obtain ⟨G,F,V,E,_,_,_,_,_,_,_,_,ρ,q,f,x,j,hi,hq,hf,hv,hx,hj,hl⟩ := h
  obtain ⟨hc,ho⟩ := LowRank.order_class ρ hi q hq f hf hv x hx hj hl
  rw [pow_mul]
  exact (aut_of_class f hf hx hc).trans (Nat.pow_le_pow_left (ho d hd) _)

end GI.Simple
