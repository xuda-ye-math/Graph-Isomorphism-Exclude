module

public import Isomorphism.LogSquared.RelativeRAM.Power.Layout

@[expose] public section

/-! # Replicate cells along the quotient projection and run the real inner solve -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic
open GI.RAM.First.Quartic
variable {v : α → Shell}
namespace Description
variable (h : Description Γ v)
include h

variable (z : ∀ i, (v i).CellsIn)
    (w : Word Γ (fun i => Focus.grid (v i).D.base (z i)))
include w

set_option maxHeartbeats 550000 in
theorem leaves : Word Γ (fun i => Focus.grid (v i).D.base (Star.leaves (v i).π (z i))) := by
  let n := fun i => (v i).degree
  let m := fun i : Σ i, Fin (n i) => n i.1
  have p := (h.parent.liftFin n).liftFin m
  have a := p.atPoint (x := fun i => i.1.2) ((Num.finIndex Γ n).liftFin m)
  have b := p.atPoint (x := Sigma.snd) (Num.finIndex _ m)
  apply Focus.grid_word (R := fun i => (v i).D.base)
    (M := fun i => Star.leaves (v i).π (z i)) h.degree
  exact Focus.grid_cell (Γ := (Γ.bindFin n).bindFin m) (R := fun i => (v i.1.1).D.base) (M := fun i => z i.1.1)
    ((h.coord.size.liftFin n).liftFin m) ((h.rows.liftFin n).liftFin m) ((w.liftFin n).liftFin m)
    (fun i => (v i.1.1).π.parent i.1.2) (fun i => (v i.1.1).π.parent i.2) a b

theorem input : Word Γ (fun i => ((v i).start (z i)).input) := by
  apply ((Fields.frame_word h.levels).append (h.leaf.append (h.leaves z w))).congr
  intro i
  unfold State.input State.packetOf Shell.start
  apply congrArg (List.append _)
  simp only [Graph.FirstPlans.Frame.Layers.packet,Tables.Packet.encode,header,
    First.Request.header,List.append_assoc]
  rw [← List.append_assoc (Codec.nat.put (columns (v i).D.base (v i).τ).length)]
  rfl

theorem inner : Plays Γ (fun i => (v i).x.X.log ((v i).sub (z i)))
    (fun i => (v i).y.result ((v i).sub (z i))) := by
  simp_rw [Shell.run]
  exact h.env.climb (fun i => (v i).start (z i)) (h.input z w)

end Description

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
