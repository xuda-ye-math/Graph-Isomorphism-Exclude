module

public import Isomorphism.LogSquared.FrameRAM.CascadeTotal
public import Isomorphism.LogSquared.FrameRAM.SweepResult

@[expose] public section

/-! # Use the strict boundary service after the last surviving batch -/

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
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open GI.Service Support
variable {r : α → Root} {a : α → Node} {j : ∀ i, Trail (r i).a (a i)} {p : ∀ i, (a i).Model}
variable {l : ∀ i, List (a i).v.P.I} {k : α → ℕ} {f : α → Policy}

variable {ys : ∀ i, List (a i).Y} {D : ∀ i, (a i).Book (l i)}
  {R : ∀ i, Model.Room (p i)}

theorem finishSweep (h : Entry Γ a l) (points : PointsRead Γ a ys)
    (context : ContextData Γ a l p R D) (coeff : Nonunit.Visible Γ (fun i => (a i).scalarBasis))
    (scale : Scale Γ a) (large : ∀ i, (a i).z.M < (a i).v.active)
    (positive : ∀ i, 0 < (a i).v.d) (strict : StrictSolver Γ a)
    (g : ∀ i, (a i).Filters (l i) (4*(a i).z.t))
    (w : Word Γ (fun i => (a i).output (swept (screens (g i))))) : Solved Γ a := by
  refine h.viaSweep (h.spans scale) (fun i => screens (g i)) points (fun _ => rfl) w ?_
  intro β Δ e inc z _ K s u v y gap
  have c := (context.pull inc).tail z K s
  have q : Equipped Δ u :=
    ⟨fun i => l (e i),fun i => ys (e i),fun i => (p (e i)).tail (z i) (K i) (s i),
      fun i => Model.Room.tail (z i) (K i) (s i) (R (e i)),
      fun i => (D (e i)).tail (z i) (K i) (s i),v,y,c.cuts,c.ready,c.book,coeff.weaken inc⟩
  exact strict inc u q (fun i => (a (e i)).tailProfile (z i) (K i) (s i))
    (fun _ => rfl) (fun i => positive (e i)) (fun i => large (e i)) gap

theorem Prepared.equipped (u : Prepared Γ r a j p) : Equipped Γ a := by
  let L := fun i => (j i).restrictLedger (r i).L (p i)
  exact ⟨orders j,fun i => (L i).ys,p,fun i => (L i).room,fun i => (L i).D,
    u.localBase.entry,u.localBase.points,u.localBase.cuts,u.localBase.ready,u.localBase.read,u.ring⟩

theorem Prepared.close (u : Prepared Γ r a j p) (ends : Ends Γ (fun i => (r i).Q))
    (large : ∀ i, (a i).z.M < (a i).v.active)
    (g : ∀ i, (a i).Filters (orders j i) (4*(a i).z.t))
    (w : Word Γ (fun i => (a i).output (swept (screens (g i))))) : Solved Γ a := by
  let L := fun i => (j i).restrictLedger (r i).L (p i)
  have d : ContextData Γ a (orders j) p (fun i => (L i).room) (fun i => (L i).D) :=
    ⟨u.localBase.cuts,u.localBase.ready,u.localBase.read⟩
  obtain ⟨_,strict⟩ := ends.localize (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩
    a (fun i => (u.fits i).ok)
  exact finishSweep u.localBase.entry u.localBase.points d u.ring u.scale large u.pos strict g w
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
