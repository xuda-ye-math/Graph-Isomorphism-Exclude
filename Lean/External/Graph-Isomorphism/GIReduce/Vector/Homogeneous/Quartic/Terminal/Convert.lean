module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Price
public import GIReduce.Bound.Height.Routes.Pending

@[expose] public section

/-!
# One quotient intersection as a short dialogue

The top size counts the denoted quotient. The input size is measured
on the original permutation domain. A request over that domain may use
a larger numerical class label, but its block count and auxiliary group
must satisfy the actual degree bound.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Bound

variable {G L : Type} [Group G] [Group L] {k s d n : ℕ}
    {R : Numbered k s G} {μ : G →* L}
    {j : Internal d} {F : Frame j} {c : Rules} {r : Rates} {H : Hint d R μ}

structure Limits (F : Frame j) (c : Rules) (r : Rates) (H : Hint d R μ) (n : ℕ) : Prop where
  bits : (r.localPrice.bits.eval (Scales.mk d).P n)^14 ≤ c.prices.bits.eval (Scales.mk d).P j.measure
  top : Nat.clog 2 (Nat.card L) ≤ F.scale * c.ambient.eval (Scales.mk d).P
    (Nat.clog 2 j.measure + 1)
  degree : r.auxiliary.eval (Scales.mk d).P (Nat.clog 2 n + 1) + 1 ≤
    (F.maxLog + 1) * c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)
  index : F.topLog = 0 → H.top.logIndex ≤ (d+2+Nat.clog 2 j.measure)^c.index

structure Call (d : ℕ) (r : Rates) (n : ℕ) (G : Type) [Group G] (k : ℕ) where
  val : Tables.Question k G
  small : Small d val
  degree : val.extra.degree ≤ r.auxiliary.eval (Scales.mk d).P (Nat.clog 2 n + 1)

variable (h : Limits F c r H n) (w : Call d r n G k)

theorem allowed (h : Limits F c r H n)
    (hw : w.val.measure R ≤ r.localPrice.bits.eval (Scales.mk d).P n) :
    F.Allowed c (H.request w.val w.small) :=
  ⟨(H.measure w.val w.small).trans ((Nat.pow_le_pow_left hw 14).trans h.bits),
    (congrArg (Nat.clog 2) H.order).le.trans h.top,
    (Nat.succ_le_succ w.degree).trans h.degree,h.index⟩

def convert (h : Limits F c r H n) (w : Call d r n G k) : F.ShortProgram c w.val.Reply :=
  if hw : w.val.measure R ≤ r.localPrice.bits.eval (Scales.mk d).P n then
    .charge (H.fee w.val w.small r.operation) <|
      .ask ⟨H.request w.val w.small,allowed w h hw⟩ fun z => .done (H.recover w.val w.small z)
  else .done none

variable (f : F.ShortAnswers c)

theorem convert_correct (hw : w.val.measure R ≤ r.localPrice.bits.eval (Scales.mk d).P n)
    (hf : ∀ u ∈ (convert h w).requests f, u.val.Good (f u)) (full : Full μ w.val) :
    w.val.Good s ((convert h w).run f) := by
  simp only [convert,dite_eq_left hw] at hf ⊢
  exact H.recover_good w.val w.small _ (hf _ (List.mem_cons_self ..)) full

theorem convert_priced (hw : w.val.measure R ≤ r.localPrice.bits.eval (Scales.mk d).P n) :
    Query.Within (fun u => u.val.measure) f (convert h w)
      ((Table.cost r).limits (Scales.mk d) (w.val.measure R)) := by
  simp only [convert,dite_eq_left hw]
  simp only [Query.Within,Query.localCost,Query.requests,Nat.add_zero,
    Prices.limits,Table.cost,Monomial.eval,pow_zero,one_mul]
  refine ⟨H.fee_bound w.val w.small r.operation,le_rfl,?_⟩
  intro u hu
  obtain rfl := List.mem_singleton.mp hu
  exact H.measure w.val w.small

end GI.Vector.Homogeneous.Terminal
