module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Request
public import Isomorphism.SingleExponential.Auxiliary.Components.Grid
public import Isomorphism.SingleExponential.Auxiliary.SmallTable.Solver

@[expose] public section

/-!
# Reassembling a non-full restriction

Each row uses the replies at all tails. The coset assembly restores
the exact table of the radical relaxation, so a full solution set
would contradict the failed test.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open GI.Auxiliary.SingleExponential.Operators

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Double.Site Double.Site.Prepared
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

namespace Part
open Adaptive First.Quartic.Inflation Affine.Mixed
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

open GI.Auxiliary.Normalization GI.Position.BudgetTest

variable {w : Site} {r : Hand} {a : Part w}

namespace IdealBatch

variable (x : IdealBatch a r)

abbrev Slot := Fin (x.D.size * x.tails.length)
abbrev position (k : x.Slot) := (@finProdFinEquiv x.D.size x.tails.length).symm k
abbrev Packet (k : x.D.Index × Fin x.tails.length) := (x.input k.1 k.2).job.q.Reply
abbrev Raw := ∀ k : x.Slot, x.Packet (x.position k)

variable (u : x.Raw)

abbrev row (i : x.D.Index) (t : Fin x.tails.length) := Grid.unpack (A := x.Packet) u i t
abbrev reply (i : x.D.Index) (t : Fin x.tails.length) := (x.row u i t).answer

def cell (i j : x.D.Index) : Output (x.T i j) where
  answer := Passive.cell x.embed x.passiveList x.D x.tails i j (x.reply u i)
  exact := by
    apply Passive.cell_exact _ (Cuts.commute x.three.parts x.H x.L x.d) _ _ _ _ _ _
      x.passive_eq x.cover (x.level.compatible x.relaxed.rules)
    intro t b hb g
    exact (x.at_tail i t j hb g).trans (and_congr_right fun _ =>
      Set.ext_iff.mp (x.row u i t).exact.symm g)
  short := Passive.short _ _ _ _ _ _ _

theorem cells : Tables.entries (fun i j => (x.cell u i j).answer) = x.T :=
  funext fun i => funext fun j => (x.cell u i j).exact

def table : Tables.Input w.x.K where
  rows := x.D.size
  action := x.D.action
  cell i j := (x.cell u i j).answer
  compatible := (x.cells u).symm ▸ x.level.compatible x.relaxed.rules

theorem solutions : (x.table u).solutions = Matches x.D.action x.T := by
  change Matches x.D.action (Tables.entries (fun i j => (x.cell u i j).answer)) = _
  rw [x.cells]

def problem : SmallTable.Problem where
  G := w.x.K
  s := w.j.degree
  u := a.q.u
  faithful := a.q.faithful
  gens := a.q.gens
  top := a.q.top
  t := x.table u
  bound := by
    intro i j v hv
    have h := card_le_degree_pow (RightAction.ofPerm a.q.u)
      (by rw [RightAction.toPerm_ofPerm]; exact a.q.faithful)
    rw [Nat.card_fin,← pow_two] at h
    have e := ((x.cell u i j).short v hv).trans h
    exact ((Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp e).trans
      (Nat.pow_le_pow_left (Nat.le_succ _) _)

def finish : Nonfull a.q.goal where
  answer := SmallTable.solver.run (x.problem u)
  contains := (Level.keep x.relaxed x.level).trans
    ((SmallTable.solver.good (x.problem u)).1.trans (x.solutions u)).symm.subset
  proper := fun e => x.failed (x.level.successful_of_full x.relaxed.rules
    (((SmallTable.solver.good (x.problem u)).1.trans (x.solutions u)).symm.trans e))

end IdealBatch

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
