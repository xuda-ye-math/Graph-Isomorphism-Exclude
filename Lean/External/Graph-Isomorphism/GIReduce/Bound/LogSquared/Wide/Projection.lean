module

public import GIReduce.Bound.LogSquared.Wide.Resolve

@[expose] public section

/-!
# Cost transfer for a wide second pass

Reserve a polynomial in the packet length for changes of presentation.
As with the narrow case, realizing this reserve is a separate bit cost
obligation. No charge on the local projection is copied into a child.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G H : Type} [Group G] [Group H] {d D s q : ℕ}

open GI.LogSquaredBudget (sum)
variable {k N w a b : ℕ} (r : Short D) (h : Admissible r d)
    (S : Project D k) (hs : S.Correct) (e : ℕ) (hk : SmallIndex k N r.topQuestion)

def resolve : Query (Reply (d := d) (s := r.squareDegree)) r.Reply :=
  let ans := S.run N r.topQuestion hk
  .charge (ans.2 + r.measure^(8+e)) (ask r h ans.1 (hs N r.topQuestion hk))

variable (f : ∀ x : AtDegree d r.squareDegree, Reply x)

theorem sound (hf : ∀ x ∈ (resolve r h S hs e hk).requests f, x.val.Good (f x)) :
    r.Good ((resolve r h S hs e hk).run f) :=
  ask_good r h f _ (hs N r.topQuestion hk) hf

theorem branching : ((resolve r h S hs e hk).requests f).length ≤ 1 :=
  (ask_cost r h f _ (hs N r.topQuestion hk)).2

theorem price (hp : S.Priced a b) (hD : D ≤ (d+2)^w) (hn : r.measure ≤ N) :
    (resolve r h S hs e hk).localCost f ≤
      LogSquaredBudget (a*(w+2)^2+0) (b+(8+e)+1) N d := by
  rw [resolve,Query.localCost,(ask_cost r h f _ (hs N r.topQuestion hk)).1,Nat.add_zero]
  exact sum ((hp _ _ hk).trans (transfer hD))
    ((Nat.pow_le_pow_left (hn.trans (Nat.le_add_right _ 2)) _).trans (Exact.ordinary _ _ _))

end GI.LogSquared.Wide
