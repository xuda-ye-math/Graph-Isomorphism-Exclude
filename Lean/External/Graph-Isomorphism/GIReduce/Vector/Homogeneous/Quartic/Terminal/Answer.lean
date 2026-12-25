module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Cost
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Substitute
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Terminal

@[expose] public section

/-!
# Installing a quotient computation at the terminal node

All short calls use the ambient, degree and index bounds of the
same root. The cost of obtaining the invisible subgroup by the
operator probe is added once. In the solvable-image case no list
for a cyclic subgroup and no short call are needed.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Quartic GI.Tables GI.Bound

set_option exponentiation.threshold 32768

variable {p d u w v n e : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {A : Relative N u w v}
    {C : Split.Cyclic A.top.ker d u} {t : Raised.Plan} {j : Internal d}
    {R : Frame j} {r : Rates}

structure Packet (r : Rates) (n : ℕ) (A : Relative N u w v) (y : N.VectorPair) where
  body : Terminal.Dialogue d r n N.G (d + Fintype.card P) N.Raw
  valid : Terminal.Sound (fun z => Terminal.Projected (Fintype.card P) A.denote z.val) body y.Good
  priced : Terminal.Priced (presentation N) body

def Direct.answer (R : Frame j) (t : Raised.Plan) (hd : 5 ≤ d)
    (h : Raised.Late.Fits j (RelativeRate.tariff t r) t.other)
    (budget : Mixed.Budget t e) (hn : N.Bounds (vectorSize t j))
    (hs : Group.IsSolvable N.action.left.range) (y : N.VectorPair) :
    TerminalAnswer R t N y where
  body := .charge (Direct.units hs y) (.done (Direct.reply hs y))
  valid _ _ := Direct.correct hs y
  localCost _ := by
    rw [Query.localCost,Query.localCost,Nat.add_zero]
    have h2 := (by decide : 2 ≤ 16).trans hn.large
    refine le_trans ?_ (RelativeRate.work hd h h2)
    exact (Size.up h2 (Direct.units_le hs y hn (vector_degree budget j)) (by decide : 26715 ≤ 32768)).trans
      (Nat.le_add_left _ _)
  requests _ := Nat.zero_le _

variable (S : LiftList A C) (y : N.VectorPair)

def LiftList.answer (hd : 5 ≤ d) (h : Raised.Late.Fits j (RelativeRate.tariff t r) t.other)
    (budget : Mixed.Budget t e) (hn : N.Bounds (vectorSize t j))
    (limits : Terminal.Limits R t.rules r S.terminal (vectorSize t j))
    (q : Packet r (vectorSize t j) A y) : TerminalAnswer R t N y where
  body := .charge S.units (Terminal.run limits q.body)
  valid f hf := Terminal.projected limits q.body f q.priced q.valid hf
  localCost f := by
    rw [Query.localCost,Nat.add_comm]
    have h2 := (by decide : 2 ≤ 16).trans hn.large
    refine le_trans ?_ (RelativeRate.work hd h h2)
    exact Nat.add_le_add (Terminal.priced limits q.body f ((by decide : 2 ≤ 5).trans hd)
      h2 q.priced).1 (Size.up h2 (S.units_le hn (vector_degree budget j)) (by decide))
  requests f := by
    have h2 := (by decide : 2 ≤ 16).trans hn.large
    exact (Terminal.priced limits q.body f ((by decide : 2 ≤ 5).trans hd) h2 q.priced).2.1.trans
       (RelativeRate.calls h)

end GI.Vector.Homogeneous.Relative
