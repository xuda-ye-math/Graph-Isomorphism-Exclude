module

public import GIReduce.Bound.Ordinary.Elementary.CellLedger
public import GIReduce.Bound.Ordinary.Elementary.Available
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Enumeration

@[expose] public section

/-!
# Direct orbit tables inside an ordinary local equation

A direct table uses the same label action and the same semantic fibers
as the chart table. Each cell is shortened in the original faithful
action. Consequently the ordinary table reduction receives the usual
size and request bounds.

The local ledger counts blocks of parameter-dependent work. The lemma
`direct_cost` bounds all traversals and temporary lists by the recorded
charge times the fixed parameter factor `workScale d ^ 31`. A RAM
realization must still implement its formulas within the physical
budget, including this local work.
-/

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Bound GI.Tables GI.Vector.Affine.Job GI.Quartic
open GI.Vector.Homogeneous.Terminal.Nonprincipal

variable {d p n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {x : GI.Vector.Affine.Job N}
    (hz : N.Bounds n) (hs : N.action.Simple)
    (hn : ¬ GI.Vector.Affine.Principal N.action x.f) (w : x.Seed)

def directFee (n : ℕ) := n^31

theorem direct_size (hz : N.Bounds n) : N.SmallTable n (Rows.build w hs hn).table := by
  refine ⟨(w.row_bound hs hn).trans hz.dimension,?_⟩
  intro (i : w.Row) (j : w.Row) z he
  change (Rows.build w hs hn).entry i j = some z at he
  rw [Rows.entry_eq] at he
  exact (((Rows.build w hs hn).get (w.index.symm i)).cell (w.index.symm j)).short z he

include hz in
theorem direct_cost :
    (Rows.build w hs hn).cost ≤ workScale d ^ 31 * directFee n :=
  (Rows.build w hs hn).priced hz hs hn

theorem direct_price (a : ℕ) (h : 16 ≤ n) :
    directFee n ≤ projectedCap d n ^ (12 + Seed.pairPower a) := by
  have h' : 31 ≤ 12 + Seed.pairPower a := by
    unfold Seed.pairPower Seed.chartPower
    omega
  exact (Nat.pow_le_pow_right (by omega : 0 < n) h').trans
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos) _)

end GI.Faithful.Ordinary.OrbitSolver
