module

public import Isomorphism.LogSquared.FrameRAM.LocalDetectCoordinates

@[expose] public section

/-! # Recovering each large factor as a subgroup in the current action table -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
open GI.LogSquared.Wide.Wire GI.Service
variable {g h : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}
open DualAxis.Detect
variable {p r : α → ℕ} {k : ∀ i, High (a i).G (p i) (r i)}

namespace Paired
variable (d : Paired Γ f) (hr : Num Γ r)
    {j : ∀ i, (k i).I}
include d hr

theorem axisAt (hj : Num Γ (fun i =>
    Roster.rank ((a i).positions (k i)).after (j i))) :
    Member Γ (a := a) (fun i => Detect.axis (k i) (j i)) := by
  let y := fun i => ((a i).positions (k i)).rep (j i)
  have hy := (d.positions hr k).ascend j hj
  have hx := (d.accepted (section_num hr)).rank y hy
  have e : (fun i => Detect.axis (k i) (j i)) = (fun i => Detect.twice (y i).val) := by
    funext i
    have hit : (Detect.axes (k i)).index (y i) = j i := ((a i).positions (k i)).right (j i)
    exact (congrArg (Detect.axis (k i)) hit.symm).trans
      ((Detect.axes (k i)).index_spec (y i)).symm
  rw [e]
  exact d.twice (g := fun i => (y i).val) hx

theorem liftAt (hj : Num Γ (fun i =>
    Roster.rank ((a i).positions (k i)).after (j i))) :
    Member Γ (a := fun i => (a i).cut (k i).E) (fun i => (Detect.cover (k i) (j i)).L) := by
  constructor
  intro β Δ e inc g hg
  have h := ((d.high hr k).pull inc).forget (d.toRead.pull inc) g hg
  apply ((d.axisAt hr hj).test inc _ h).congr
  intro i
  exact congrArg bit (propext (Subgroup.mem_map_iff_mem (k (e i)).E.subtype_injective))

end Paired
end Local

end Node

end GI.LogSquared.FrameRAM
end
