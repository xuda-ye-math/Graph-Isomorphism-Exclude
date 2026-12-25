module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPoint
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyJoint

@[expose] public section

/-! # Read the two types of product generators on the right interval -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
namespace Read
variable {a : α → Assembly} (h : Read Γ a)
include h

theorem diagonal (x : ∀ i, (a i).s.π.ker)
    (hx : Scan.Table Γ (fun i => (a i).radial (x i))) :
    Scan.Table Γ (fun i => (a i).joined ((x i).val,(1,x i))) := by
  let g := fun i => ((1 : ∀ j, (a i).T j),x i)
  have z := h.regular g h.neutral hx
  have k := h.join (fun i => (x i).val) g hx z
  exact Word.congr k (fun _ => rfl)

theorem axis (j : ∀ i, (a i).s.live) (g : ∀ i, (a i).T (j i))
    (hj : Num Γ (fun i => Roster.rank (a i).s.order (j i)))
    (hg : Num Γ (fun i => Roster.rank (labels a i (j i)) (g i))) :
    Scan.Table Γ (fun i => (a i).regular (Pi.mulSingle (j i) (g i),1)) := by
  let y : ∀ i, (a i).G := fun i => (Pi.mulSingle (j i) (g i),(1 : (a i).s.π.ker))
  have s := h.spike j g hj hg
  have k := h.regular y s (neutralImage (fun i => (a i).radial) h.degree)
  exact Word.congr k (fun _ => rfl)

end Read
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
