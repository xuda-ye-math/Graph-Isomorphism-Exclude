module

public import GIReduce.Abelian.Heavy.Charge
public import GITheory.Abelian.Heavy.Crossing

@[expose] public section

/-!
# A counted normal series on the cover

A row retains the endpoints of one available section. The proof that
the rows cover every first occurrence applies even to subgroups with
no normality hypothesis. Adding the computed row masses gives the
exact mass above the starting denominator.
-/

namespace GI.Abelian.Heavy.Compute

open GI.Height GI.Service GI.Vector.Affine.Search Subgroup Function

variable {G X : Type} [Group G] {n : ℕ}

structure Row (A : Node G n) where
  lower : Node G n
  upper : Node G n
  above : A.group ≤ lower.group
  kind : Layer lower.group upper.group

variable [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain G X)
    (s : List G) (hs : listGroup s = ⊤) (A B : Node G (Fintype.card X))

def Row.weight {A : Node G (Fintype.card X)} (r : Row A) :=
  charge D r.lower r.upper r.kind

structure Series (A B : Node G (Fintype.card X)) (k : ℕ) where
  rows : List (Row A)
  short : rows.length ≤ k
  covers : ∀ C : Subgroup G, ¬ C ≤ B.group →
    ∃ r ∈ rows, C ≤ r.upper.group ∧ ¬ C ≤ r.lower.group
  total : ∀ [Finite G], mass G = mass B.group + (rows.map (Row.weight D)).sum

namespace Series

def finish (k : ℕ) (h : B.group = ⊤) : Series D A B k where
  rows := []
  short := Nat.zero_le _
  covers C hn := (hn (le_top.trans h.ge)).elim
  total := by
    intro _
    rw [h,mass.congr Subgroup.topEquiv]
    rfl

def advance {k : ℕ} (ha : A.group ≤ B.group) (u : B.Head)
    (tail : Series D A u.upper k) : Series D A B (k+1) where
  rows := ⟨B,u.upper,ha,layer B u⟩ :: tail.rows
  short := Nat.succ_le_succ tail.short
  covers := by
    intro C hc
    by_cases h : C ≤ u.upper.group
    · exact ⟨_,List.mem_cons_self,h,hc⟩
    obtain ⟨r,hr,le,hn⟩ := tail.covers C h
    exact ⟨r,List.mem_cons_of_mem _ hr,le,hn⟩
  total := by
    intro _
    rw [tail.total,interval u.strict.le,List.map_cons,List.sum_cons,add_assoc]
    simp only [Row.weight,charge_eq]

def loop (k : ℕ) (B : Node G (Fintype.card X)) (ha : A.group ≤ B.group)
    (h : Nat.card G ≤ 2^k * Nat.card B.group) : Series D A B k := by
  have : Finite G := Finite.of_injective _ D.faithful
  cases k with
  | zero =>
    rw [pow_zero,one_mul] at h
    exact finish D A B _ (B.group.eq_top_of_card_eq (le_antisymm B.group.card_le_card_group h))
  | succ k =>
    if he : B.includes D s then
      have hl := (B.includes_iff D s).mp he
      rw [hs] at hl
      exact finish D A B _ (top_unique hl)
    else
      have hn : B.group ≠ ⊤ := fun ht => he ((B.includes_iff D s).mpr (ht ▸ le_top))
      let u := B.oneStep D s hs hn
      have h' : Nat.card G ≤ 2^k * Nat.card u.upper.group := by
        rw [pow_succ,mul_assoc] at h
        exact h.trans (Nat.mul_le_mul_left _ (subgroup_doubles u.strict))
      exact advance D A B ha u (loop k u.upper (ha.trans u.strict.le) h')

def build : Series D A A (Fintype.card X ^ 2) :=
  loop D s hs A _ A le_rfl (by
    have : Finite G := Finite.of_injective _ D.faithful
    exact (power_bound D).trans (Nat.le_mul_of_pos_right _ Nat.card_pos))

end Series

def total := ((Series.build D s hs A).rows.map (Row.weight D)).sum

theorem total_eq {K : Type} [Group K] [Finite K] {π : G →* K}
    (onto : Surjective π) (ker : π.ker = A.group) : total D s hs A = mass K := by
  have : Finite G := Finite.of_injective _ D.faithful
  have h := mass.surjection π onto
  rw [ker,(Series.build D s hs A).total] at h
  exact Nat.add_left_cancel h

end GI.Abelian.Heavy.Compute
