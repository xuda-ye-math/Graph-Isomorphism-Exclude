module

public import Isomorphism.LogSquared.FrameRAM.RegularPanel

@[expose] public section

/-! # Compute the regular charts and ownership tests of a passive arrival -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
namespace PassiveView
variable {v : Node} {r W : ℕ} (b : PassiveView v r W)
    (u : RegularOrder b.family.T b.Z)

def numbered : b.Chart := ⟨u.degree,u.action,u.faithful⟩

variable {a : α → Node} {r' W' : α → ℕ}
    (p : ∀ i, PassiveView (a i) (r' i) (W' i))
    {d : ∀ i, RegularOrder (p i).family.T (p i).Z}

abbrev targets (d : ∀ i, RegularOrder (p i).family.T (p i).Z) :=
  fun i => ((p i).numbered (d i)).node

theorem portTests (h : RegularOrder.Read Γ d) :
    Ports.Read Γ (p := fun i => ((p i).numbered (d i)).model)
      (fun i => Numbered.ports (targets p d i) (d i)) (fun i => (d i).sites.rows) :=
  Numbered.portTests (targets p d) h

theorem pointTests (h : RegularOrder.Read Γ d) :
    PointsRead Γ (targets p d) (fun i => (d i).tail.rows) :=
  Numbered.pointTests (targets p d) h

end PassiveView
end Node
end GI.LogSquared.FrameRAM
end
