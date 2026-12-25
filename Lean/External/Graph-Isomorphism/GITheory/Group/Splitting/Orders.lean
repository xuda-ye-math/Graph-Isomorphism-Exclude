module

public import GITheory.Group.Splitting.Blocks
public import GITheory.Group.Splitting.LargeOrder
public import GITheory.Group.Splitting.Periods

@[expose] public section

/-!
# Orders of permutation sections with bounded element orders

A primitive image either omits its alternating group or has small
degree, by the explicit long even permutation. Passing through the
block kernel gives the same bound on arbitrary actions.
-/

namespace GI.Splitting

open Equiv Primitive RightAction

def Limited (n : ℕ) (G : Type*) [Group G] : Prop := ∀ g : G, orderOf g ≤ n^16

variable {n : ℕ} {G T : Type*} [Group G] [Group T]

theorem Limited.sub (h : Limited n G) (K : Subgroup G) : Limited n K := by
  intro x
  rw [← Subgroup.orderOf_coe x]
  exact h x

theorem Limited.image [Finite G] (h : Limited n G) (p : G →* T) :
    Limited n p.range := by
  intro x
  obtain ⟨g,rfl⟩ := p.rangeRestrict_surjective x
  have : Finite p.range := Finite.of_surjective _ p.rangeRestrict_surjective
  exact (Nat.le_of_dvd (orderOf_pos g) (orderOf_map_dvd p.rangeRestrict g)).trans (h g)

def scale (n : ℕ) := 2^194 + (64 * height n)^2

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem factorial_bound (n : ℕ) : n.factorial ≤ n^(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.factorial_succ, Nat.succ_sub_one,pow_succ']
      exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ _) _))

variable {X : Type*} [Finite X] {H : Subgroup (Perm X)}

theorem primitive_size (h : Limited n H) (hp : (action H).Primitive) :
    Nat.card H ≤ scale n ^ (Nat.card X-1) := by
  classical
  let := Fintype.ofFinite X
  have := hp.nontrivial
  by_cases hna : alternatingGroup X ≤ H
  · have hsmall : Nat.card X ≤ scale n := by
      by_contra! hlt
      rw [Nat.card_eq_fintype_card] at hlt
      have hx : (64 * height n)^2 ≤ Fintype.card X :=
        (Nat.le_add_left _ _).trans hlt.le
      obtain ⟨a,ha,hl⟩ := long_even hx
      have he := h ⟨a,hna ha⟩
      rw [← Subgroup.orderOf_coe] at he
      exact hl.not_ge he
    apply (Subgroup.card_le_card_group H).trans
    rw [Nat.card_perm]
    exact (factorial_bound _).trans (Nat.pow_le_pow_left hsmall _)
  · have h2 := Fintype.one_lt_card (α := X)
    rw [Nat.card_eq_fintype_card (α := X)]
    refine (Primitive.order hp hna).trans (le_trans ?_ (Nat.pow_le_pow_left
      (show 2^194 ≤ scale n from Nat.le_add_right _ _) _))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem section_size {X : Type*} [Finite X] (H : Subgroup (Perm X)) (h : Limited n H) :
    Nat.card H ≤ scale n ^ (Nat.card X-1) := by
  classical
  cases subsingleton_or_nontrivial H with
  | inl hs =>
    rw [Nat.card_eq_one_iff_unique.mpr ⟨hs,inferInstance⟩]
    exact Nat.one_le_pow _ _ (scale_pos _)
  | inr hn =>
    have hρ : Function.Injective (action H).toPerm := by
      rw [toPerm_ofPerm]
      exact H.subtype_injective
    rcases (action H).primitive_or_partition (MonoidHom.id H) Function.surjective_id
        (by rw [MonoidHom.ker_eq_bot _ hρ]; exact bot_le) with hp | ⟨r,hr,hb,ht⟩
    · exact primitive_size h hp
    have : Nonempty X := by
      by_contra! he
      exact hb (Setoid.ext (fun x _ => isEmptyElim x))
    let := Fintype.ofFinite (Quotient r)
    apply order_blocks hr hρ
    · have := blocks_smaller hb
      exact section_size (X := Quotient r) _ (h.image _)
    · intro i
      have := block_smaller ht i
      exact section_size (X := Block i) _ ((h.sub hr.kernel).image _)
termination_by Nat.card X

theorem double_limited {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {H : Subgroup (Perm X)} (hd : Double H) (hna : ¬ alternatingGroup X ≤ H) :
    Limited (Nat.card X) H := by
  intro g
  rw [← Subgroup.orderOf_coe, Nat.card_eq_fintype_card]
  exact element_order hd hna g.property

end GI.Splitting
