module

public import Isomorphism.LogSquared.MarkedRAM.Combined
public import Isomorphism.LogSquared.LinearRAM.Wire
public import Isomorphism.LogSquared.LinearRAM.Tagged

@[expose] public section

/-! # Sending and receiving under the two outer tags -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LinearPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.LogSquared.Wide.Principal (Schedule)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.LogSquared.CoreRAM GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM (AuxWire)
open Job Job.Link Track
universe i
variable {l w u a b m : ℕ} {x : Wire.Job} {main : GI.CFSG} {c : Rules}
    (N : Net.{i} x main c w u l a b m) (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)
    (z : x.OrdinaryAt l) (extra : N.X.Job → Prop)

local notation "go" => ordinaryCalls N h z


open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open GI.Vector.Affine (Principal)
open GI.Quartic.Large.Linear
open GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage

variable (inc : (Active.packets x.F l x.hd).Inclusion N.X)

structure MarkedWires : Prop where
  input : ∀ v, E.input (inc.place v) = false :: (MarkedChart.packet v).input
  output : ∀ v y, E.output (inc.place v) y =
    (MarkedChart.packet v).output (cast (inc.result v) y)

theorem marked_ticket (yes : MarkedWires N E inc) (v : Active.Packet x.F l x.hd) :
    (true :: (encoding N h E).wire.input (.inr (inc.place v)),
      answerAt N h E P f e (.inr (inc.place v))) =
    (true :: true :: false :: (MarkedChart.packet v).input,
      Jobs.response (Active.Cover v.item v.seed v.mark).subtype
        (cast (inc.result v) (auxValue N h P f e (inc.place v)))) := by
  erw [auxAnswer,yes.output v,← yes.input v]
  exact Prod.ext rfl (MarkedChart.receives v _)

variable {g : Internal x.d} {H : Frame g} (q : Item H x.hd)
    (ha : ¬ q.task.topOnly H) (hi : q.Inside (H.partSlice (some false)) H.leftover)
    (ht : H.Exact) (hs : Mixed.Source z.frame H)
    (hg : g.measure ≤ Cost.extent x.j l ^ 10) (he : GI.LogSquared.ShortClass.degreePower + 1 ≤ l)
    (y : q.task.leaf.job.Seed)
    (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)
    (r : Active.Mark q y)

abbrev markedAddress (v : Active.Question q y r) (hv : Active.Fits q y r v) :
    Active.Packet x.F l x.hd :=
  ⟨g,H,ht,hg,q,hi,ha,y,hn,r,v,hv,Active.reached q ha hi main y hn hs he r ht⟩

theorem open_channel (yes : MarkedWires N E inc) (ok : ∀ v, extra (inc.place v)) :
    Channel N h E P f e z extra q y hn r (Active.send q ha hi main hs ht hg he inc y hn r) := by
  constructor
  · intro t ht'
    exact ok (markedAddress (main := main) z q ha hi ht hs hg he y hn r t ht')
  intro t ht'
  exact congrArg (fun p => [p]) (marked_ticket N h E P f e inc yes
    (markedAddress (main := main) z q ha hi ht hs hg he y hn r t ht'))

end GI.LogSquared.Wide.Wire.LinearPlay
end
