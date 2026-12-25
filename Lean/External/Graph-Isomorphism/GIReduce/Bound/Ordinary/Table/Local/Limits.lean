module

public import GIReduce.Bound.Ordinary.Table.Local.Packet

@[expose] public section

/-!
# Dispatching table questions with a separate local action

The small-index obligation applies to the first image alone. The
second image contributes its degree to the local allowance before
the auxiliary action is added. The packet guard applies even when a
preceding reply was invalid.
-/

namespace GI.Faithful.Ordinary.Table.Local

open GI.Tables GI.Bound

variable {G : Type} [Group G] {d s : ℕ} {j : Internal d} {F : Frame j}
    {R : Numbered d s G} {S : Split R} {t : Tables.Input G} {c : Rules} {r : Rates}

structure Limits (F : Frame j) (c : Rules) (r : Rates) (S : Split R)
    (t : Tables.Input G) : Prop where
  bits : (r.localPrice.bits.eval (Scales.mk d).P (t.measure R)) ^ 14 ≤
    c.prices.bits.eval (Scales.mk d).P j.measure
  top : Nat.clog 2 (Nat.card S.top.range) ≤ F.scale * c.ambient.eval (Scales.mk d).P
    (Nat.clog 2 j.measure + 1)
  degree : S.t + r.auxiliary.eval (Scales.mk d).P (Nat.clog 2 (t.measure R) + 1) + 1 ≤
    (F.maxLog + 1) * c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)
  index : F.topLog = 0 →
    Nat.clog 2 (Nat.card S.top.range) ≤ (d + 2 + Nat.clog 2 j.measure) ^ c.index

variable (h : Limits F c r S t) (w : r.Request R t)

theorem allowed (h : Limits F c r S t)
    (hw : w.val.measure R ≤ r.localPrice.bits.eval (Scales.mk d).P (t.measure R)) :
    F.Allowed c (S.request w.val) := by
  refine ⟨(S.length w.val).trans ((Nat.pow_le_pow_left hw 14).trans h.bits), ?_, ?_, ?_⟩
  · rw [S.topLog]
    exact h.top
  · rw [S.degree]
    exact (Nat.succ_le_succ (Nat.add_le_add_left w.property S.t)).trans h.degree
  rw [S.index]
  exact h.index

def convert (h : Limits F c r S t) (w : r.Request R t) :
    Query (fun u : F.Request c => u.val.Reply) w.val.Reply :=
  if hw : w.val.measure R ≤ r.localPrice.bits.eval (Scales.mk d).P (t.measure R) then
    .charge (S.fee w.val r.operation) <|
      .ask ⟨S.request w.val, allowed w h hw⟩ fun z => .done (S.recover w.val z)
  else .done none

variable (f : ∀ u : F.Request c, u.val.Reply)

theorem convert_correct
    (hw : w.val.measure R ≤ r.localPrice.bits.eval (Scales.mk d).P (t.measure R))
    (hf : ∀ u ∈ (convert h w).requests f, u.val.Good (f u)) :
    w.val.Good s ((convert h w).run f) := by
  simp only [convert, dite_eq_left hw] at hf ⊢
  exact S.recover_good w.val _ (hf _ (List.mem_cons_self ..))

theorem convert_priced
    (hw : w.val.measure R ≤ r.localPrice.bits.eval (Scales.mk d).P (t.measure R)) :
    Query.Within (fun u => u.val.measure) f (convert h w)
      ((Table.cost r).limits (Scales.mk d) (w.val.measure R)) := by
  simp only [convert, dite_eq_left hw]
  simp only [Query.Within, Query.localCost, Query.requests,
    Nat.add_zero, Prices.limits, Table.cost, Monomial.eval, pow_zero, one_mul]
  refine ⟨S.fee_bound w.val r.operation, le_refl _, ?_⟩
  intro u hu
  obtain rfl := List.mem_singleton.mp hu
  exact S.length w.val

end GI.Faithful.Ordinary.Table.Local
