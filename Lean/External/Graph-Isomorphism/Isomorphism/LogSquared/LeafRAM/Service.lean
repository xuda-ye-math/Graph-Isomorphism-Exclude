module

public import Isomorphism.LogSquared.LeafRAM.Counts

@[expose] public section

/-! # Admitting the adaptive children at the numerical slot price -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}
variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame
open GI.LogSquared.Feedback

namespace Ticket

variable {l : ℕ} (S : Explicit.Wire.Service (l+1)) (t : Ticket k)

def session : Session k where
  t := t
  f := S.reply t.x.d t.hd
  ok := S.good t.x.d t.hd

def calls := (session S t).log main c pol

def charge := LogSquaredBudget S.a (13*S.b) (t.work main c pol) t.x.d

theorem charged (x : Session k)
    (run : ∀ j : Internal x.t.x.d, j.Compact →
      Charge S.code (l+1) (header x.t.x.d j.payload.encode) (j.encodeReply (x.f j))
        (LogSquaredBudget S.a S.b (x.t.x.d+j.measure) x.t.x.d))
    (z : Bits × Bits) (hz : z ∈ x.log main c pol) :
    Charge S.code (l+1) (header x.t.x.d z.1) z.2 (x.t.charge main c pol S) := by
  unfold Session.log at hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  obtain ⟨h,ht⟩ := x.shape main c pol j hj
  intro s hs clean
  exact (run j h.compact s hs clean).mono (Whole.lift_rate ht)

theorem children (z : Bits × Bits) (h : z ∈ t.calls main c pol S) :
    Charge S.code (l+1) (header t.x.d z.1) z.2 (t.charge main c pol S) := by
  exact charged main c pol S (t.session S) (S.run t.x.d t.hd) z h

theorem number_calls (k : ℕ) :
    Paid (work main c pol) (fun t : Ticket k => t.x.d) (fun t => (t.calls main c pol S).length) := by
  obtain ⟨a,b,h⟩ := Session.count main c pol k
  exact ⟨a,b,fun t => h (t.session S)⟩

end Ticket

end GI.LogSquared.Wide.Wire.LeafPlay
end
