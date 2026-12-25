module

public import GIReduce.Bound.Height.Normalize.Fixed
public import GITheory.Group.Services.Search.Small

@[expose] public section

/-!
# A computed rank for strict descent in paired cosets

The group order comes from a stabilizer chain, using neither an
enumeration of its elements nor an oracle for group order. Every
proper nonempty subcoset lowers its rounded binary logarithm.
The initial rank is at most the square of the paired degree.
-/

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side)

def pairDomain : Domain (A.Product B) (Fin ((s+n)+(s+n))) where
  ρ := RightAction.ofPerm (A.covers B).action
  faithful := by rw [RightAction.toPerm_ofPerm]; exact (A.covers B).injective
  points := List.finRange _
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

def rank (z : GeneratorCoset (A.Product B)) :=
  Nat.log 2 ((A.pairDomain B).order z.generators)

theorem rank_eq (z : GeneratorCoset (A.Product B)) :
    A.rank B z = Nat.log 2 (Nat.card (listGroup z.generators)) := by
  rw [rank,Domain.order_eq]

variable [Finite Q]

theorem rank_le (z : GeneratorCoset (A.Product B)) :
    A.rank B z ≤ ((s+n)+(s+n))^2 := by
  let N := (s+n)+(s+n)
  rw [A.rank_eq]
  apply (Nat.log_le_clog 2 _).trans
  apply Nat.clog_le_of_le_pow
  calc
    Nat.card (listGroup z.generators) ≤ Nat.card (A.Product B) :=
      Subgroup.card_le_card_group _
    _ ≤ Nat.card (Perm N) := Nat.card_le_card_of_injective _ (A.covers B).injective
    _ = N.factorial := by rw [Nat.card_perm,Nat.card_fin]
    _ ≤ N^N := Nat.factorial_le_pow _
    _ ≤ (2^N)^N := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = _ := by rw [← pow_mul,pow_two N]

private theorem rank_drop {H : Type} [Group H] [Finite H] {K L : Subgroup H}
    (h : K < L) : Nat.log 2 (Nat.card K) < Nat.log 2 (Nat.card L) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_succ']
  exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ Nat.card_pos.ne')).trans
    (subgroup_doubles h)

theorem rank_reverse {z v : GeneratorCoset (A.Product B)}
    (hs : v.solutions ⊆ z.solutions) (hr : ¬ A.rank B v < A.rank B z) :
    z.solutions ⊆ v.solutions := by
  have hm := hs (show v.rep ∈ v.solutions from mem_rightSet_self _ _)
  have he : z.solutions = RightSet (listGroup z.generators) v.rep :=
    rightSet_eq_of_mem hm
  rw [he] at hs ⊢
  have hk : listGroup v.generators ≤ listGroup z.generators :=
    fun g hg => (mul_mem_rightSet g _ _).mp (hs ((mul_mem_rightSet _ _ _).mpr hg))
  rw [A.rank_eq,A.rank_eq] at hr
  have hh : listGroup z.generators ≤ listGroup v.generators := by
    by_contra h
    exact hr (rank_drop (lt_of_le_not_ge hk h))
  exact fun _ h => hh h

end GI.Faithful.Linked.Presented.Side
