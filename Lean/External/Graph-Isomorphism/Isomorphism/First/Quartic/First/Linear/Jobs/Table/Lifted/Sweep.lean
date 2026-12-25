module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Trial

@[expose] public section

/-!
# One complete lower step

A pair with an empty transporter asks no questions. A nonempty
transporter contributes the ordered sweep of its trial labels.
The final recursive call is made on the matrix of merged answers.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open GI.Vector.Homogeneous.Terminal
open Labelled.Subsets (Place Permit RunsAt)

namespace Stage

variable (x : Stage) (D : x.z.At x.U)

def align (b e : x.Parent) := transporter x.z.base x.layer.action b e
def pair (b : x.Parent) (u : x.z.H) : x.Cmd :=
  x.z.S.gather (x.trial D b u)
def cell (b e : x.Parent) : x.Cmd := x.layer.align x.z.S (x.pair D) b e
def sweep := x.layer.advance x.z.S (x.pair D)
def parents := (x.sweep D).run x.z.f
def last : x.Cmd := D x.layer.action x.layer.kernel (x.parents D)

theorem parent_small : SmallCells x.z.s (x.parents D) :=
  x.layer.advance_compact x.z.S (x.pair D) x.z.f
    (fun _ _ => x.z.S.gather_compact _ _)

def parent : Board where
  z := x.z
  n := x.layer.count
  τ := x.layer.action
  c := x.parents D
  small := x.parent_small D

def setup := Fixed.Factor.setup (x.z.t.measure x.z.R) * x.z.t.measure x.z.R ^ x.Work.x.r.operation

def full : x.Cmd := Query.charge x.setup
    ((x.sweep D).bind (D x.layer.action x.layer.kernel))

theorem full_log : x.Work.log (x.full D) =
    x.Work.log (x.sweep D) ++ x.Work.log (x.last D) := by
  change (x.full D).requests x.z.f = (x.sweep D).requests x.z.f ++ (x.last D).requests x.z.f
  erw [full,Query.requests,Query.requests_bind]
  rfl

theorem full_out : x.Work.out (x.full D) = x.Work.out (x.last D) := by
  have h : (x.full D).run x.z.f = (x.last D).run x.z.f := by
    rw [full]
    exact Abelian.run_after x.z.f x.setup (x.sweep D) (D x.layer.action x.layer.kernel)
  exact congrArg x.Work.wire h

theorem parent_entry (b e : x.Parent) : x.parents D b e = (x.cell D b e).run x.z.f :=
  matrix_apply (x.cell D) x.z.f b e

theorem missing (b e : x.Parent) (h : x.align b e = none) :
    x.parents D b e = none := by
  unfold align at h
  rw [parent_entry]
  unfold cell OrbitLayer.align
  erw [h]
  rfl

theorem present (b e : x.Parent) (t : GeneratorCoset x.z.H) (h : x.align b e = some t) :
    x.parents D b e = shrink x.z.base (GeneratorCoset.merge (x.Work.results (x.trial D b t.rep))) := by
  unfold align at h
  rw [parent_entry]
  unfold cell OrbitLayer.align
  erw [h]
  exact x.Work.collect_output _

end Stage

end GI.Quartic.TableRAM.Lifted.Cover


