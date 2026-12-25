module

public import GIReduce.Bound.LogSquared.Wide.Select
public import GIReduce.Bound.LogSquared.Wide.Cut

@[expose] public section

/-!
# The remaining ordinary obligation after the orbit test

The fallback receives only exact frames with a nontrivial local
kernel and a failed orbit test. Both alternatives are uniform over
all admissible replies. The trace estimates hold for arbitrary replies.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G L : Type} [Group G] [Group L] {d D q k s : ℕ} {μ : G →* L}
open GI.Bound GI.Faithful.Ordinary
namespace Origin
variable {j : Internal d} {F : Frame j} {w p : ℕ} {c : Rules}

structure Continuation (c : Rules) (w : ℕ) (hd : 5 ≤ d) where
  expand (j : Internal d) (F : Frame j) : F.Exact → Residual F c hd →
    Query (fun y : Packet F c w => y.val.Reply) j.Reply

namespace Continuation
variable {hd : 5 ≤ d} (U : Continuation c w hd) (hc : c.prices.bits = bits w p) (e : ℕ)

def Correct : Prop :=
  ∀ (j : Internal d) (F : Frame j) he hr (f : ∀ y : Packet F c w, y.val.Reply),
    (∀ y ∈ (U.expand j F he hr).requests f, y.val.Good (f y)) →
      j.Good ((U.expand j F he hr).run f)

def Priced (a b m u : ℕ) : Prop :=
  ∀ (j : Internal d), j.Compact → ∀ (F : Frame j) he hr (f : ∀ y : Packet F c w, y.val.Reply),
    let Q := U.expand j F he hr
    Q.localCost f ≤ LogSquaredBudget a b j.measure d ∧
    (Q.requests f).length ≤ (d+2+j.degree)^m ∧
    ∀ y ∈ Q.requests f, d+2+y.val.sourceDegree ≤ (d+2+j.degree)^u

def compile : Solver c d w where
  expand j F he := .charge (j.measure^e) <|
    match hx : choose F c w p hd with
    | some A => A.query hc e
    | none => U.expand j F he ((failure F c w p hd).mp hx)

theorem correct (hu : U.Correct) : Wide.Correct (U.compile hc e) := by
  intro j F he f
  dsimp only [compile,Query.run,Query.requests]
  split
  · exact Action.correct _ hc e f
  exact hu j F he _ f

variable {a b m u : ℕ}

theorem priced (hu : U.Priced a b m u) :
    Wide.Priced (U.compile hc e) (0+((w+2)*e+a)) (e+((p+2)*e+b)+1)
      m (max (Action.exponent w p) u) := by
  constructor
  intro j hj F he f
  have hi : j.measure^e ≤ LogSquaredBudget 0 e j.measure d :=
    (Nat.pow_le_pow_left (Nat.le_add_right _ 2) e).trans (Exact.ordinary _ d e)
  dsimp only [compile,Query.localCost,Query.requests]
  split
  · rename_i A _
    obtain ⟨hw,hr,hs⟩ := A.priced hc e f hj
    have hc' := (Nat.le_mul_of_pos_right _ (LogSquaredBudget.positive a b j.measure d)).trans
      (LogSquaredBudget.product hw le_rfl)
    refine ⟨LogSquaredBudget.sum hi hc',hr.trans (Nat.one_le_pow _ _ (by omega)),?_⟩
    exact fun y hy => (hs y hy).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  rename_i hx
  obtain ⟨hw,hr,hs⟩ := hu j hj F he ((failure F c w p hd).mp hx) f
  have hc' := (Nat.le_mul_of_pos_left _ (LogSquaredBudget.positive ((w+2)*e) ((p+2)*e)
    j.measure d)).trans (LogSquaredBudget.product le_rfl hw)
  refine ⟨LogSquaredBudget.sum hi hc',hr,?_⟩
  exact fun y hy => (hs y hy).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

end Continuation
end Origin
end GI.LogSquared.Wide
