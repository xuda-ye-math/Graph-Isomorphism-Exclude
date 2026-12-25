module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Sweep
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Triples

@[expose] public section

/-!
# The request and reply order of the lower sweep

The retained child answers are the unshifted answers. The outer
order is that of the pair matrix and the inner order is that of
the representative list. Missing pairs retain their empty slots
but consume no calls.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open GI.Vector.Homogeneous.Terminal
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack (frames)

namespace Stage

variable (x : Stage) (D : x.z.At x.U)

abbrev Slot := Abelian.Triples.Id x.m x.L.reps.length
abbrev slots := Abelian.Triples.jobs x.m x.L.reps.length

def raw (s : x.Slot) : x.Reply :=
  match x.align s.1.1 s.1.2 with
  | none => none
  | some t => (x.child D s.1.1 t.rep s.2).run x.z.f

def log (s : x.Slot) : List x.Work.x.Request :=
  match x.align s.1.1 s.1.2 with
  | none => []
  | some t => x.Work.log (x.trial D s.1.1 t.rep s.2)

def reply (s : x.Slot) := x.Work.wire (x.raw D s)
def replies := frames (x.reply D) x.slots

theorem pair_log (b e : x.Parent) :
    (List.finRange x.L.reps.length).flatMap (fun j => x.log D ((b,e),j)) =
    x.Work.log (x.cell D b e) := by
  unfold log align cell OrbitLayer.align
  dsimp only
  cases transporter x.z.base x.layer.action b e with
  | none => simp [Place.log,Query.requests]
  | some t => exact (x.Work.collect_log (x.trial D b t.rep)).symm

theorem all_log : x.slots.flatMap (x.log D) = x.Work.log (x.sweep D) := by
  have eq : x.Work.log (x.sweep D) =
      (Tables.Layer.pairs x.m).flatMap (fun p => x.Work.log (x.cell D p.1 p.2)) := by
    change (matrix (x.cell D)).requests x.z.f = _
    erw [matrix,Query.requests_bind,Query.requests,List.append_nil,Collect.requests]
  rw [eq,slots,Abelian.Triples.jobs,List.product,List.flatMap_assoc]
  apply List.flatMap_congr
  intro p _
  rw [List.flatMap_map]
  exact x.pair_log D _ _

theorem short (h : x.z.Short (B := x.U) D) (s : x.Slot) : Compact x.z.s (x.raw D s) := by
  unfold raw
  cases x.align s.1.1 s.1.2 with
  | none => exact fun _ e => nomatch e
  | some t => exact h _ _ _

theorem shifted (b e : x.Parent) (t : GeneratorCoset x.z.H)
    (ht : x.align b e = some t) (i : x.Index) :
    shift (x.target t.rep i) (x.raw D ((b,e),i)) = (x.trial D b t.rep i).run x.z.f := by
  rw [trial_run,raw]
  dsimp only
  rw [ht]

end Stage

end GI.Quartic.TableRAM.Lifted.Cover


