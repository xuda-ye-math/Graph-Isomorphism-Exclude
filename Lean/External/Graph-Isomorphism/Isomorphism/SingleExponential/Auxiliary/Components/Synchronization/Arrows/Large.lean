module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Scan
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Wide
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Data

@[expose] public section

/-!
# The failed large level of the synchronization tree

A failed large level is answered by one table on its parents. Every cell is one exact
comparison on a movement subgroup, hence a delayed entry of the same degree. The batch is
charged with the integer eighth root of the number of parents as orbit parameter, and the
solved table is a proper restriction of the comparison.

The table itself, with its displayed cells, is the input of this module. The handler turns
it into the task of the site and the renderer replays that task.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Double.Site Double.Site.Prepared
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

variable {α : Type} {Γ : Context α} {w : α → Site} {c : ℕ} {f : entries.Steps c}
    {d : ∀ i, Displayed (w i).x} {a : ∀ i, Part (w i)}

namespace Part
open Adaptive First.Quartic.Inflation Affine.Mixed
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

/-- A priced table for a site, with orbit parameter `t`. -/
structure LargeBoard {w : Site} (a : Part w) (t c : ℕ) where
  board : Board a.q
  wide : board.Wide t w.j.dimension c

/-- A construction of the table of exact comparisons between the parents of a failed large
level, priced at the integer eighth root of the number of parents. -/
abbrev LargeTable (c : ℕ) :=
  ∀ {w : Site}, Displayed w.x → ∀ (a : Part w), a.Bounds →
    ∀ {r : Hand} (A : a.q.DemandAt r), A.Linear →
    Tree.SquarePaid A (Fintype.card w.j.X) (allowance w) →
    ∀ F : Tree.FailedLarge A a.q.gens (Fintype.card w.j.X) largeLevelC,
      LargeBoard a (eighthRoot F.deck.size) c

/-- The physical contract of the table of a failed large level. -/
def LargeTable.Renders (k : LargeTable c) : Prop :=
  ∀ {α : Type} {Γ : Context α} {w : α → Site} {d : ∀ i, Displayed (w i).x}
      {f : entries.Steps c} (a : ∀ i, Part (w i)) (h : ∀ i, (a i).Bounds)
      {r : Hand} (A : ∀ i, (a i).q.DemandAt r) (lin : ∀ i, (A i).Linear)
      (b : ∀ i, Tree.SquarePaid (A i) (Fintype.card (w i).j.X) (allowance (w i)))
      (F : ∀ i, Tree.FailedLarge (A i) (a i).q.gens (Fintype.card (w i).j.X) largeLevelC),
    Input f Γ w d → Listed Γ (fun i => (a i).q) r A →
    CoverRAM.Display Γ (fun i => (a i).q.u) (fun i => (F i).deck) →
    Listed Γ (fun i => (a i).q) r (fun i => (F i).child) →
    Synchronization.Tree.ProjMap Γ (fun i => (F i).proj) →
    Board.Visible Γ (fun i => (a i).q)
      (fun i => (k (d i) (a i) (h i) (A i) (lin i) (b i) (F i)).board)

variable (k : LargeTable c) (hk : k.Renders) (S : SmallTable.Solver)

section

variable {w : Site} (d : Displayed w.x) (a : Part w) (h : a.Bounds)

/-- The handler of the `failedLarge` branch. -/
def failedLarge {r : Hand} (A : a.q.DemandAt r) (lin : A.Linear)
    (b : Tree.SquarePaid A (Fintype.card w.j.X) (allowance w))
    (F : Tree.FailedLarge A a.q.gens (Fintype.card w.j.X) largeLevelC) :
    Reduction.Result a c :=
  .task (((k d a h A lin b F).board.wide (k d a h A lin b F).wide).task a
    ((k d a h A lin b F).board.finish S))

end

variable (v : Input f Γ w d) (h : ∀ i, (a i).Bounds)
include v

include hk in
/-- The physical renderer of the `failedLarge` branch. -/
theorem failedLarged {r : Hand} (A : ∀ i, (a i).q.DemandAt r) (lin : ∀ i, (A i).Linear)
    (b : ∀ i, Tree.SquarePaid (A i) (Fintype.card (w i).j.X) (allowance (w i)))
    (F : ∀ i, Tree.FailedLarge (A i) (a i).q.gens (Fintype.card (w i).j.X) largeLevelC)
    (u : Listed Γ (fun i => (a i).q) r A)
    (D : CoverRAM.Display Γ (fun i => (a i).q.u) (fun i => (F i).deck))
    (B : Listed Γ (fun i => (a i).q) r (fun i => (F i).child))
    (P : Synchronization.Tree.ProjMap Γ (fun i => (F i).proj)) :
    Reduction.Delivered f Γ w a
      (fun i => (a i).failedLarge k S (d i) (h i) (A i) (lin i) (b i) (F i)) :=
  Reduction.Delivered.task _ (fun _ => rfl)
    (wideBoarded S v a _ _ (fun i => (k (d i) (a i) (h i) (A i) (lin i) (b i) (F i)).wide)
      (hk a h A lin b F v u D B P) u.known.toPresented)

omit v in
/-- A procedure for a failed large level, in the shape used by the synchronization
assembler. -/
abbrev LargeFailed (c : ℕ) :=
  ∀ {w : Site}, Displayed w.x → ∀ (a : Part w), a.Bounds →
    ∀ {r : Hand} (A : a.q.DemandAt r), A.Linear →
    Tree.SquarePaid A (Fintype.card w.j.X) (allowance w) →
    Tree.FailedLarge A a.q.gens (Fintype.card w.j.X) largeLevelC →
      Reduction.Result a c

omit v in
/-- The physical contract of a procedure for failed large levels. -/
def LargeFailed.Renders (k : LargeFailed c) : Prop :=
  ∀ {α : Type} {Γ : Context α} {w : α → Site} {d : ∀ i, Displayed (w i).x}
      {f : entries.Steps c} (a : ∀ i, Part (w i)) (h : ∀ i, (a i).Bounds)
      {r : Hand} (A : ∀ i, (a i).q.DemandAt r) (lin : ∀ i, (A i).Linear)
      (b : ∀ i, Tree.SquarePaid (A i) (Fintype.card (w i).j.X) (allowance (w i)))
      (F : ∀ i, Tree.FailedLarge (A i) (a i).q.gens (Fintype.card (w i).j.X) largeLevelC),
    Input f Γ w d → Listed Γ (fun i => (a i).q) r A →
    CoverRAM.Display Γ (fun i => (a i).q.u) (fun i => (F i).deck) →
    Listed Γ (fun i => (a i).q) r (fun i => (F i).child) →
    Synchronization.Tree.ProjMap Γ (fun i => (F i).proj) →
    Reduction.Delivered f Γ w a
      (fun i => k (d i) (a i) (h i) (A i) (lin i) (b i) (F i))

omit v in
/-- A table for every failed large level gives a procedure for failed large levels. -/
def LargeTable.failed (k : LargeTable c) (S : SmallTable.Solver) : LargeFailed c :=
  fun d a h _ A lin b F => a.failedLarge k S d h A lin b F

omit v in
theorem LargeTable.failed_renders (k : LargeTable c) (hk : k.Renders)
    (S : SmallTable.Solver) : LargeFailed.Renders (@LargeTable.failed c k S) :=
  fun _ h _ A lin b F v u D B P => failedLarged k hk S v h A lin b F u D B P

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
