module

public import Isomorphism.LogSquared.TowerRAM.Square

@[expose] public section

/-! # Exact bookkeeping for the marked orbit matrix -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.RAM.First.Quartic.Inflation GI.LogSquared.Feedback
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.LogSquared.Affine.Raw (Item)
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open RecoveryPlay
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

open GI.Faithful.Ordinary.Frame.Mixed
open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
open GI.LogSquared.Affine (Marker)

namespace Grid
variable {t : Setup} (u : Grid t) (i j : u.nodes)


open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open GI.Quartic.Large.Linear

abbrev batch := Active.batch u.q u.z u.cells
abbrev matrix := Active.raw u.q u.z (t.port.output u.batch)
abbrev eventsAt (a b : u.nodes) := t.port.log (u.call a b)
abbrev packed := Batch.packed (fun a : u.nodes => Batch.packed
  (fun b : u.nodes => Solvable.reply (Jobs.cover u.q.task.leaf.frame) (u.matrix a b)))

theorem order : (u.z.orbitPairs u.gamma).flatMap (fun z => u.eventsAt z.1 z.2) =
    t.port.log u.batch := by
  simp only [batch,Active.batch,Sweep.Port.log,GI.LogSquared.Feedback.events,GI.Tables.Collect.requests,
    List.flatMap_assoc,eventsAt,call,gamma,Setup.port]

theorem result_eq : u.matrix i j = (u.result i j).data := by
  exact congrArg GI.Vector.Affine.Frame.Clipped.data
    (GI.Tables.Collect.at_index _ _ _ _ (u.z.orbitPairs_mem u.gamma i j))

theorem returned_at (ht : u.H.Exact) (m : ℕ) (ord : u.q.task.Ordered) :
    Returned t.main t.e t.port ⟨⟨⟨t.d,t.hd,u.g,u.H,ht,m⟩,u.q,ord,u.ha⟩,u.z,u.hn⟩
      i j (u.eventsAt i j) (u.matrix i j) := by
  rw [u.result_eq]
  exact u.returned ht m ord i j

end Grid

end GI.LogSquared.Wide.Wire.TowerPlay
end
