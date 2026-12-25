module

public import GIReduce.Bound.Ordinary.Linked.Walk

@[expose] public section

/-!
# Charging the rooted rounds

The charge for a round includes computing its ball, scanning the
generator list, forming the marked top and expanding the incidence
matrix. The independent solver accounts for each local comparison
and its top table. The number of rounds is at most the row count.
-/

namespace GI.Faithful.Linked.Input

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] [DecidableEq G]
    {d m s k n l a : ℕ} (t : Input d m s k n G Q)
    (A : Parts t.S.rows (Fin l)) {j : Internal d} {F : Frame j}
    {c : Rules} {r : Tables.Rates} {p : Monomial}
    (T : Tables.Reduction r d) (R : t.Routed A F c r p a)
    (i : Fin k) (b : Fin n → Bool) (u : ℕ)
    (f : ∀ y : F.Request c, y.val.Reply)

def roundWork (r : Tables.Rates) (p : Monomial) :=
  (Perfect.raise p.asWork (14+r.operation)).plus (totalWork r (cube p))

def walkWork (r : Tables.Rates) (p : Monomial) := p.asWork.product (roundWork r p)

def walkCalls (r : Tables.Rates) (p : Monomial) := p.product (totalCalls r (cube p))

include R in
omit [DecidableEq G] in
theorem turn_charge (hd : 5 ≤ d) :
    t.width^(14+r.operation) + (totalWork r (cube p)).eval (Scales.mk d).F j.measure ≤
      (roundWork r p).eval (Scales.mk d).F j.measure := by
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  rw [Perfect.raise_eval]
  exact Nat.add_le_add_right (Nat.pow_le_pow_left (R.width.trans (p.work_eval
    (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)) _) _

theorem turn_priced (hd : 5 ≤ d) (hp : T.Priced) (v : Answer (t.S.isotropy i)) :
    (t.turn A T R i b u v).localCost f ≤ (roundWork r p).eval (Scales.mk d).F j.measure ∧
    ((t.turn A T R i b u v).requests f).length ≤
      (totalCalls r (cube p)).eval (Scales.mk d).P j.measure := by
  have hw := t.turn_charge A R hd
  simp only [turn,Query.localCost,Query.requests]
  split
  · exact ⟨(Nat.add_le_add_left (Nat.zero_le _) _).trans hw,Nat.zero_le _⟩
  split
  · rename_i z h
    obtain ⟨ha,hb⟩ := independent_priced _ T (t.stage_ready A R i u b z h) f hd hp
    simp only [Query.localCost_bind,Query.localCost,Nat.add_zero,
      Query.requests_bind,Query.requests,List.append_nil]
    exact ⟨(Nat.add_le_add_left ha _).trans hw,hb⟩
  exact ⟨(Nat.add_le_add_left (Nat.zero_le _) _).trans hw,Nat.zero_le _⟩

theorem walk_count (hd : 5 ≤ d) (hp : T.Priced) :
    (t.walk A T R i b u).localCost f ≤ (u+1) * (roundWork r p).eval (Scales.mk d).F j.measure ∧
    ((t.walk A T R i b u).requests f).length ≤
      (u+1) * (totalCalls r (cube p)).eval (Scales.mk d).P j.measure := by
  induction u with
  | zero =>
    simp only [walk,Query.localCost,Query.requests,List.length_nil,Nat.add_zero,zero_add,one_mul]
    exact ⟨(Nat.pow_le_pow_right t.positive (by omega : 8+r.operation ≤ 14+r.operation)).trans
      ((Nat.le_add_right _ _).trans (t.turn_charge A R hd)),Nat.zero_le _⟩
  | succ v ih =>
    obtain ⟨ha,hb⟩ := t.turn_priced A T R i b v f hd hp ((t.walk A T R i b v).run f)
    rw [walk,Query.localCost_bind,Query.requests_bind,List.length_append,Nat.succ_mul,
      Nat.succ_mul (v+1)]
    exact ⟨Nat.add_le_add ih.1 ha,Nat.add_le_add ih.2 hb⟩

theorem walk_priced (hd : 5 ≤ d) (hp : T.Priced) :
    (t.walk A T R i b k).localCost f ≤ (walkWork r p).eval (Scales.mk d).F j.measure ∧
    ((t.walk A T R i b k).requests f).length ≤
      (walkCalls r p).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hc⟩ := t.walk_count A T R i b k f hd hp
  have hk := t.dimensions.2.2.1.trans R.width
  rw [walkWork,walkCalls,Monomial.product_eval,Monomial.product_eval]
  exact ⟨hw.trans (Nat.mul_le_mul_right _ (hk.trans
    (p.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _))),
    hc.trans (Nat.mul_le_mul_right _ hk)⟩

end GI.Faithful.Linked.Input
