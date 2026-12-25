module

public import Isomorphism.LogSquared.TerminalRAM.Displacements
public import Isomorphism.LogSquared.DescentRAM.Run

@[expose] public section

/-! # Recover the initial affine equation of the large-index branch -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideEnd

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.LogSquared.Wide.Wire.Payload (Host)
open GI.LogSquared.Wide.VectorEntry.Carrier (atJob pairQuery)
open GI.LogSquared.Wide
open GI.LogSquared.Wide.Wire.Payload.Motion (Leaf)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Faithful.Ordinary.Frame.Quartic

variable {α : Type} {Γ : Context α} {e : ℕ}
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.Vector.Homogeneous.Relative
variable {x : α → Scene e}

namespace Input

open GI.RAM.Quartic.Elimination

variable (h : Input Γ x)

include h

theorem initial_offsets :
    Word Γ (fun i => (x i).rows ((x i).N.gens.map (x i).delta)) := by
  let l := fun i => (x i).N.gens
  let f := fun i g => cover (x i).N g
  let n := fun i => (l i).length
  have gens := h.core.data.columns.gens
  have ht := Atom.Probe.entries (l := l) (f := f) gens h.core.data.degree
  exact map_rows (p := fun i => (x i).y.prime) (V := fun i => (x i).N.V)
    (l := l) (cs := fun i => (x i).N.coords.tests) (fun i => (x i).delta)
    h.core.data.count ((h.liftFin n).displacement (fun z => (l z.1).get z.2) ht)

theorem equation :
    Affine.Data Γ (M := fun i => (x i).N) (fun i => cover (x i).N)
      (fun i => Descent.equation (x i).pair) := by
  have data := Split.Presentation.affine h.core.data
  exact ⟨data.prime,data.degree,data.width,data.perms,data.basis,h.initial_offsets,
    data.actions,h.subtract (fun i => (x i).pair.target) h.core.data.target⟩

end Input

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideEnd
end
