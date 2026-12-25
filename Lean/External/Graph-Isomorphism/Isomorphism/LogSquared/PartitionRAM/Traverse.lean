module

public import Isomorphism.LogSquared.PartitionRAM.Read

@[expose] public section

/-! # A single traversal supplies the two differently labelled passes -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.PartitionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.FrameTable GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Replay
open GI.LogSquared.Wide.Wire (Family Projections Projector Responses Job Site Phase)

open GI.LogSquared.Replay.Assembly
variable {c : Rules} {w e : ℕ} (S : Assembly c w e)

theorem visible (shape : Scripted S)
    (walk : Job.Traversable S.family S.proj S.f e) : S.CutVisible := by
  intro α Γ v h hp hd hw
  let y := fun i => task S (v i) (h i)
  let p := fun i => (y i).pair S.proj S.f e
  let q := fun i z => S.middle (v i) (target S (v i) (h i) z)
  let l := fun i => order S (v i) (h i)
  let a := fun i => (y i).j.encodeReply ((plan S (v i) (h i)).run (answer S (v i) (h i)))
  have trace : Plays Γ (fun i => (l i).map (p i)) a :=
    (walk y (initial S v h hp hd hw)).congr
      (fun i => events_singleton _ _ (p i)) (fun _ => rfl)
  have r := rename l p q (fun i => same S (v i) (h i)) trace
    (fun g z hw => send S v h g z hw)
  refine r.congr ?_ (fun i => outcome S (v i) (h i) shape)
  intro i
  rw [sequence S _ _ shape,List.map_map]
  rfl

theorem joint (main : GI.CFSG) (shape : Scripted S) (pj : Projector S.proj 43)
    {p : Program} (leaf : LogSquaredWindow.Implements 107 S.leaf p)
    (walk : Job.Traversable S.family S.proj S.f e) :
    (∃ g x y, FullBound g x y ∧ LogSquared.Measured g x y) ∧ Nonempty (Explicit.Wire.Service 39) :=
  S.joint main pj leaf (visible S shape walk) (Job.outer _ _ _ _ walk)

end GI.LogSquared.PartitionRAM
end
