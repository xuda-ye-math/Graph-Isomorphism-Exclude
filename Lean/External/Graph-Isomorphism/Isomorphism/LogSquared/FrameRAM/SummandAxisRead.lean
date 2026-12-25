module

public import Isomorphism.LogSquared.FrameRAM.SummandAxis

@[expose] public section

/-! # No second scan over the other projections is needed for a pure factor -/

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
namespace Inputs
variable {p : α → Plan} {main : CFSG} (h : Inputs Γ main p)
include h
theorem pureRows (k : ∀ i, Fin (p i).length) (hk : Num Γ (fun i => (k i).val)) :
    PermList Γ (fun i => ((p i).pureRows (k i)).map (p i).v.act) := by
  let _ := Clock.short main
  have a := Socle.Input.chosen (c := fun i => (p i).stage (k i).val)
    h (Socle.Input.current h hk) (fun i => (p i).active (k i))
  have one : PermList Γ (fun i => [(p i).v.act ((p i).seed (k i))]) :=
    (PermList.empty (fun i => (p i).v.n)).cons a
  have roots : PermList Γ (fun i => (p i).s.map (p i).v.act) := h.roots
  have ker : PermList Γ (fun i => (p i).t.map (p i).v.act) := h.ker
  apply Word.congr (((roots.normal one h.degree).append ker).compressed h.degree)
  intro i
  let v := (p i).v
  dsimp only [Plan.pureRows]
  rw [v.reduce,List.map_append,GI.Service.Domain.normal,
    Image.normal_map _ v.D.faithful _ v.D.covers v.act v.faithful v.size,
    List.map_cons,List.map_nil]

theorem axis (j : ∀ i, (p i).I)
    (hj : Num Γ (fun i => Roster.rank (p i).sites (j i))) :
    PermList Γ (fun i => ((p i).axis (j i)).map (p i).v.act) :=
  pureRows h (fun i => (p i).number.symm (j i)) (hj.congr fun i => (p i).address _)

end Inputs

end Summand

end Node

end GI.LogSquared.FrameRAM
end
