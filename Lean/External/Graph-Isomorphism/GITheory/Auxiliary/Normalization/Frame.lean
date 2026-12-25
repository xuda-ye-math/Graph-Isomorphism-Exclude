module

public import GITheory.Auxiliary.Normalization.Cell

@[expose] public section

/-!
# A faithful reading of the surviving letters

A frame retains the original group type and action. Restricting the
group never requires transporting the input vectors to a new type.
-/

namespace GI.Auxiliary.Normalization

open Equiv

variable {G X : Type*} [Group G] [DecidableEq X]
  {π : G →* Perm X} {s : ℕ} {K L : Subgroup G}

def volume (l : List (Cell X)) := (l.map Cell.size).sum

def score (s : ℕ) (l : List (Cell X)) := (l.map fun c => c.cost s).sum

structure Frame (π : G →* Perm X) (s : ℕ) where
  K : Subgroup G
  cells : List (Cell X)
  valid : ∀ c ∈ cells, c.Valid π s K
  width : volume cells ≤ s
  faithful : ∀ g ∈ K, (∀ c ∈ cells, c.Fixed π g) → g = 1

namespace Frame

variable (f : Frame π s)

def budget := score s f.cells

noncomputable def rank := f.budget + Nat.log 2 (Nat.card f.K)

def restrict (L : Subgroup G) (h : L ≤ f.K) : Frame π s where
  K := L
  cells := f.cells
  valid c hc := (f.valid c hc).restrict h
  width := f.width
  faithful g hg := f.faithful g (h hg)

theorem cap : f.budget ≤ (106 + 2*bits s) * s := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ f.width)
  unfold volume
  rw [← List.sum_map_mul_left]
  exact List.sum_le_sum fun c hc => price_cap s (f.valid c hc).pos c.pending_le

theorem bank_pos : 0 < 2^f.budget := Nat.two_pow_pos _

theorem rank_mono [Finite G] (z : Frame π s) (hl : z.K ≤ f.K)
    (h : z.budget < f.budget) : z.rank < f.rank := by
  have hc := Nat.log_mono_right (b := 2) (Subgroup.card_le_of_le hl)
  unfold rank
  omega

theorem rank_lt [Finite G] (h : L < f.K) : (f.restrict L h.le).rank < f.rank := by
  have he : Nat.card L * L.relIndex f.K = Nat.card f.K := by
    have e := Subgroup.card_mul_index (L.subgroupOf f.K)
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe h.le).toEquiv] at e
    exact e
  have hp : L.relIndex f.K ≠ 0 := by
    intro e
    rw [e,mul_zero] at he
    exact Nat.card_pos.ne he
  have hn : L.relIndex f.K ≠ 1 := fun a => h.not_ge (Subgroup.relIndex_eq_one.mp a)
  have hm := Nat.mul_le_mul_left (Nat.card L) (show 2 ≤ L.relIndex f.K by omega)
  rw [he] at hm
  have hc := Nat.log_mono_right (b := 2) hm
  rw [Nat.log_mul_base (by decide) (Nat.card_pos.ne')] at hc
  exact Nat.add_lt_add_left hc f.budget

end Frame

end GI.Auxiliary.Normalization
