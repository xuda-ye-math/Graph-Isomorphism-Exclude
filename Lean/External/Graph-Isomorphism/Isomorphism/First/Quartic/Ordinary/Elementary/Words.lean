module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Selector
public import Isomorphism.First.Quartic.First.Linear.Jobs.Affine

@[expose] public section

/-!
# The three bodies following the tag of an actual elementary call

A top packet uses only the descended affine frame. An active packet
carries an origin or seed before the shared ambient and leaf records.
There is no logical test of principality at this selector.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

open GI.Faithful.Ordinary.Elementary GI.Quartic.Large.Linear
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {hd : 5 ≤ d} {j : Internal d} {F : Frame j}
    (measure : ℕ) (q : Elementary.Call F hd k)

def mode : Elementary.Branch q.request.task F → Mode
  | .top _ => .top
  | .active (.linear _ _) _ => .linear
  | .active (.perfect _ _) _ => .perfect

def topWord (t : q.request.task.leaf.job.Through (q.request.task.top F)) :=
  Codec.nat.put measure ++ First.Quartic.Inflation.Affine.packet
    (q.request.task.top F).range.subtype t.job

def activeWord (s : q.request.task.leaf.job.Shape) :=
  (Jobs.shapeWord s).tail ++ Codec.nat.put measure ++ Jobs.affineData q.request.task F

def body : Elementary.Branch q.request.task F → Bits
  | .top t => topWord measure q t
  | .active s _ => activeWord measure q s

theorem tagged (b : Elementary.Branch q.request.task F) :
    (Jobs.affineBranch measure q.request.task F b).input = (mode q b).tag (body measure q b) := by
  cases b with
  | top => rfl
  | active s _ => cases s <;> rfl

theorem input :
    (Jobs.affinePacket measure q).input =
      (mode q q.request.branch).tag (body measure q q.request.branch) :=
  tagged measure q _

theorem linear_word (v : q.request.task.leaf.frame.V)
    (h : q.request.task.leaf.job.origin = some v) :
    activeWord measure q (.linear v h) =
      First.Quartic.Inflation.Affine.row q.request.task.leaf.frame.coords v ++
        Codec.nat.put measure ++ Jobs.affineData q.request.task F := rfl

theorem perfect_word (w : q.request.task.leaf.job.Seed)
    (h : ¬ GI.Vector.Affine.Principal q.request.task.leaf.frame.action q.request.task.leaf.job.f) :
    activeWord measure q (.perfect w h) =
      let N := q.request.task.leaf.frame
      let r := Jobs.cover N
      let c := Codec.permutation _
      (c.list.put (w.lower.gens.map r) ++ c.list.put (w.upper.gens.map r) ++ c.put (r w.seed)) ++
        Codec.nat.put measure ++ Jobs.affineData q.request.task F := rfl

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
