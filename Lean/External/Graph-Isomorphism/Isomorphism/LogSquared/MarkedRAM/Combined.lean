module

public import Isomorphism.LogSquared.MarkedRAM.Channel

@[expose] public section

/-! # All exterior requests precede the optional chart visit -/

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

variable {g : Internal x.d} {H : Frame g} (q : Item H x.hd)
    (y : q.task.leaf.job.Seed)
    (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)
    (r : Active.Mark q y)
    (L : Active.Ports q y hn r z N.X) (fee : ℕ)

local notation "sup" => x.supply P f e
local notation "take" => ticket N h E P f e z
local notation "kept" => anchor N h extra

variable {work calls : ℕ} (A : Active.First q y x.F c w u work calls)

abbrev earlyLog := events A.body sup (Local.outside (encoding N h E).wire sup)

def combined (v : q.Reply) (s : Script) : Prop :=
  ∃ t, delivery (x := x) q y r (A.body.run sup).val v t ∧
    s = earlyLog N h E P f e q y A ++ t

theorem combine (k : Channel N h E P f e z extra q y hn r L) :
    Supported N h E P f e z extra (Active.perfect go q y hn r A L fee)
      (combined N h E P f e q y r A) := by
  let step := fun v : Active.Pair q y => Active.visit go q y hn r v.val v.property L fee
  have tail := visit N h E P f e z extra q y hn r L fee
    (A.body.run sup).val (A.body.run sup).property k
  obtain ⟨t,ht,resp⟩ := tail.covered
  refine ⟨tail.keeps,earlyLog N h E P f e q y A ++ t,?_,t,?_,rfl⟩
  · exact Local.Capture.bind (fun v => (step v).body)
      (Local.Capture.external A.body) ht
  · change delivery (x := x) q y r (A.body.run sup).val
      ((A.body.bind fun v => (step v).body).run sup) t
    rw [Query.run_bind]
    exact resp

end GI.LogSquared.Wide.Wire.LinearPlay
end
