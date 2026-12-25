module

public import Isomorphism.SingleExponential.Auxiliary.Components.Schedule.Visible
public import Isomorphism.SingleExponential.Auxiliary.Components.GridRAM
public import Isomorphism.SingleExponential.Auxiliary.Double.Program

@[expose] public section

/-!
# A same-degree batch on translated movement stabilizers

The retained frame has the same letters as its parent. In particular
the delayed charge, the size inheritance and the original permutation
domain use the actual parent of the comparison, independently of
the number of distinct source stabilizers.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double

open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open Adaptive First.Quartic.Inflation Affine.Mixed GI.Position.BudgetTest
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

namespace Schedule

variable {c : ℕ}

variable {w : Site} (a : Part w) (s : Schedule w.j.p w.x.K w.j.dimension c)

def pending (j : Fin s.n) : Pending where
  e := (s.request j).entry a.q.D a.q.π a.q.inj
  parent := w.j.dimension
  orbit := s.t
  ht := s.ht
  small := s.small j
  room := s.room j

variable (j : Fin s.n)

def frame : (s.pending a j).Frame :=
  Frame.retain (q := a.base) (s.request j).K (s.request j).B.goal (ternary _ _ _ _)
    _ (s.pending a j).delayed.hM a.frame le_top (s.request j).l (s.request j).top

theorem inherited : w.x.size.Inherited (s.frame a j).size := by
  have h := Frame.inherited (q := a.base) (s.request j).K (s.request j).B.goal
    (ternary _ _ _ _) _ (s.pending a j).delayed.hM a.frame le_top
    (s.request j).l (s.request j).top
  have e := a.inherited
  exact ⟨h.same.trans e.same,h.sub.trans e.sub,h.cut.trans e.cut⟩

theorem exact : (s.frame a j).solutions = (s.request j).B.goal :=
  Frame.retained_solutions (q := a.base) (s.request j).K (s.request j).B.goal
    (ternary _ _ _ _) _ (s.pending a j).delayed.hM a.frame le_top
    (s.request j).l (s.request j).top

def issue : w.parent.Child c (.same s.t s.ht) :=
  entries.child (p := s.pending a j) w.x (s.frame a j) (s.inherited a j) rfl rfl

theorem cost : entries.space (s.issue a j).val.p ≤ w.j.env := by
  change w.j.p ≤ w.j.env
  exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)

def unpack (r : ∀ j, (s.issue a j).val.Answer) : s.Replies :=
  fun k => ⟨(r k).answer, (r k).exact.trans (s.exact a k), (r k).short⟩

variable (finish : s.Replies → Nonfull a.q.goal)

def back (r : s.Replies) : w.x.Restriction :=
  returnTo w.x ((finish r).weaken a.keeps)

def batch : Batch w.parent c where
  k := .same s.t s.ht
  n := s.n
  count := s.count
  issue := s.issue a
  back r := s.back a finish (s.unpack a r)

def task : w.Task c :=
  ⟨(s.batch a finish).instruction entries.normal,fun f {_} hj =>
    (s.batch a finish).preserves (entries.contract f) entries.space (s.cost a) hj⟩

def returned (f : entries.Steps c) : s.Replies :=
  s.unpack a (fun j => (entries.contract f).probeAnswer w.parent (s.issue a j))

end Schedule

end GI.RAM.Auxiliary.SingleExponential.Components
