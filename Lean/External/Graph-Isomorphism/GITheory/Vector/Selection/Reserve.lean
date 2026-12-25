module

public import GITheory.Vector.Selection.Charge

@[expose] public section

/-!
# A single product over the original hierarchy

Every subgroup uses the same list of parents. Only images on more
than d children enter the product. A charge at one parent leaves the
other factors available, without any independence assumption.
-/

noncomputable section

namespace GI.Selection

open GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq X] {ρ : RightAction G X}

def budget (d : ℕ) (K : Subgroup G) (l : List (Site ρ)) : ℕ :=
  (l.map (fun v => v.reserve d K)).prod

def weight (l : List (Site ρ)) : ℕ := (l.map Site.arity).sum

structure Priced (d D : ℕ) (v : Site ρ) : Prop where
  index : v.stab.index ≤ D
  large : d < v.arity → Nat.card v.moves.toPerm.range ≤ 2^(97*v.arity)

variable (d : ℕ) (K J : Subgroup G) (l : List (Site ρ))

omit [DecidableEq X] in
theorem budget_mono (h : J ≤ K) : budget d J l ≤ budget d K l := by
  induction l with
  | nil => exact le_rfl
  | cons v l ih => exact Nat.mul_le_mul (v.reserve_mono d K J h) ih

omit [DecidableEq X] in
theorem budget_pos : 0 < budget d K l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons v l ih => exact Nat.mul_pos (v.reserve_pos d K) ih

omit [DecidableEq X] in
theorem budget_bound {D : ℕ} (hp : ∀ v ∈ l, Priced d D v) :
    budget d K l ≤ 2^(97*weight l) := by
  induction l with
  | nil => simp [budget,weight]
  | cons v l ih =>
    have hv : v.reserve d K ≤ 2^(97*v.arity) := by
      rw [Site.reserve]
      split
      next h =>
        exact (Nat.card_le_card_of_injective _
          (Subgroup.inclusion_injective (Subgroup.map_le_range _ _))).trans
            ((hp v List.mem_cons_self).large h)
      next => exact Nat.one_le_pow _ _ (by decide)
    have he : weight (v::l) = v.arity + weight l := rfl
    rw [he,Nat.mul_add,Nat.pow_add]
    exact Nat.mul_le_mul hv (ih fun w hw => hp w (List.mem_cons_of_mem _ hw))

omit [DecidableEq X] in
theorem budget_at {v : Site ρ} (hv : v ∈ l) (hle : J ≤ K) {a b : ℕ}
    (h : a * v.reserve d J ≤ b * v.reserve d K) : a * budget d J l ≤ b * budget d K l := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem hv
  have he (P : Subgroup G) : budget d P (s ++ v::t) = v.reserve d P * budget d P (s++t) := by
    simp only [budget,List.map_append,List.map_cons,List.prod_append,List.prod_cons,Nat.mul_left_comm]
  rw [he,he,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul h (budget_mono _ _ _ _ hle)

variable [Finite G] {D b : ℕ} {E F B : Finset X}

theorem charge_at (hp : ∀ v ∈ l, Priced d D v) (hle : J ≤ K) (he : Stable ρ K E)
    (hf : ∃ v ∈ l, v.Realizes E F b) (hb : Stable ρ J B) (hs : F ⊆ B) :
    volume (action ρ) K F * budget d J l ≤
      D * (Site.quota d b * 2^B.card) * budget d K l := by
  obtain ⟨v,hv,hf⟩ := hf
  apply budget_at _ _ _ _ hv hle
  apply (v.charge d _ _ hle he hf hb hs).trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hp _ hv).index)

end GI.Selection
