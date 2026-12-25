module

public import GIReduce.Bound.Ordinary.Perfect.Price
public import GIReduce.Bound.Ordinary.Linked.Call
public import GIReduce.Bound.Ordinary.Linked.Collect

@[expose] public section

/-!
# Independent matching from short table questions alone

The local operator evaluates every partial entry. Their projections
on the same top group form the final compatible table. No partial
entry service remains in this algorithm.
-/

namespace GI.Faithful.Linked.Input

open GI.Bound GI.Faithful.Ordinary

def entryWork (r : Tables.Rates) (p : Monomial) :=
  (Perfect.raise p.asWork (8+r.operation)).plus (Matching.work r (cube p))

def totalWork (r : Tables.Rates) (p : Monomial) :=
  ((Perfect.raise p.asWork 2).product (entryWork r p)).plus (Matching.work r p)

def totalCalls (r : Tables.Rates) (p : Monomial) :=
  ((Perfect.raise p 2).product (Matching.calls r (cube p))).plus (Matching.calls r p)

variable {G Q : Type} [Group G] [Group Q] [DecidableEq G] {d m s k n : ℕ}
    (t : Input d m s k n G Q) {j : Internal d} {F : Frame j}
    {c : Rules} {r : Tables.Rates} {p : Monomial}
    (T : Tables.Reduction r d) (H : t.Ready F c r p)
    (f : ∀ u : F.Request c, u.val.Reply)

theorem send_priced (hd : 5 ≤ d) (hp : T.Priced) (i j' : Fin k) :
    (t.send T H i j').localCost f ≤ (entryWork r p).eval (Scales.mk d).F j.measure ∧
    ((t.send T H i j').requests f).length ≤
      (Matching.calls r (cube p)).eval (Scales.mk d).P j.measure := by
  simp only [send,Query.localCost,Query.requests]
  have h := Monomial.plus_eval (Perfect.raise p.asWork (8+r.operation)) (Matching.work r (cube p))
    (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure)
  rw [Perfect.raise_eval] at h
  have hw := Nat.pow_le_pow_left (H.width.trans (p.work_eval (sc := Scales.mk d)
    ((by decide : 2 ≤ 5).trans hd) _)) (8+r.operation)
  split
  · exact ⟨(Nat.add_le_add hw (Nat.zero_le _)).trans h,Nat.zero_le _⟩
  rename_i u _
  obtain ⟨ha,hb⟩ := Matching.cost _ T (t.admissible H i u.rep) f hd hp (t.localSize H i u.rep)
  simp only [Query.localCost_bind,Query.localCost,Query.requests_bind,Query.requests,
    Nat.add_zero,List.append_nil]
  exact ⟨(Nat.add_le_add hw ha).trans h,hb⟩

def independent := t.solve T H.toLimits (fun i j => t.send T H i j)

theorem independent_short : Tables.Compact m ((t.independent T H).run f) :=
  t.solve_short T H.toLimits _ f

theorem independent_correct (ht : T.Correct) (hp : T.Priced) (hi : t.S.Independent)
    (hf : ∀ u ∈ (t.independent T H).requests f, u.val.Good (f u)) :
    values ((t.independent T H).run f) = t.solutions :=
  t.solve_exact T H.toLimits _ f ht hp hi
    (fun i j' h => ⟨t.send_exact T H i j' f ht hp h,t.send_short T H i j' f⟩) hf

theorem independent_priced (hd : 5 ≤ d) (hp : T.Priced) :
    (t.independent T H).localCost f ≤ (totalWork r p).eval (Scales.mk d).F j.measure ∧
    ((t.independent T H).requests f).length ≤ (totalCalls r p).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hc⟩ := t.solve_priced T H.toLimits _ f hd hp (t.send_priced T H f hd hp)
  have hn := (by decide : 2 ≤ 16).trans j.min_measure
  have hk : k ≤ p.eval (Scales.mk d).P j.measure := (le_of_lt t.dimensions.2.2.1).trans H.width
  constructor
  · apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos hn)
    rw [Monomial.product_eval,Perfect.raise_eval]
    exact hw.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (hk.trans (p.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)) _)) _)
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos hn)
  rw [Monomial.product_eval,Perfect.raise_eval]
  exact hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _)) _)

end GI.Faithful.Linked.Input
