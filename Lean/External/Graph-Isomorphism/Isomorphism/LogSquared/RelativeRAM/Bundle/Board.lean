module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Reach

@[expose] public section

/-! # Read bundle classes through concrete key and row representatives -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeBundlePlay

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
open GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.RAM.First.Affine.Chart.Letters
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.Flags

structure Board where
  x : Fiber
  n : ℕ
  ρ : RightAction x.H (Fin n)
  K : Type
  eq : DecidableEq K
  P : Star.Bundle ρ K
  key : K → Bits

attribute [instance] Board.eq

namespace Board
variable (b : Board)
abbrev item := b.K × Fin b.n
abbrev source := b.P.keys ×ˢ List.finRange b.n
abbrev index := b.P.Index
abbrev count := b.P.codes.length
abbrev number (z : b.item) := b.P.cell z.1 z.2
abbrev code (z : b.item) := Codec.nat.put z.2.val ++ b.key z.1
abbrev reps := Last.keep b.number b.source

theorem ordered : b.reps.map b.number = List.finRange b.count := by
  rw [reps,Last.map]
  have he : b.source.map b.number =
      (b.source.map (Quotient.mk b.P.rel)).map b.P.number := by
    rw [List.map_map]
    rfl
  rw [he,List.dedup_map_of_injective b.P.number.injective]
  change b.P.codes.map b.P.number = _
  rw [← indexed_values]
  exact (List.map_congr_left (fun i _ => b.P.number.apply_symm_apply i)).trans (List.map_id _)

theorem length : b.reps.length = b.count := by
  simpa only [List.length_map,List.length_finRange] using congrArg List.length b.ordered

abbrev rep (i : b.index) := b.reps.get (Fin.cast b.length.symm i)

theorem read (i : b.index) : b.number (b.rep i) = i := by
  have h := congrArg (fun l : List b.index => l[i.val]?) b.ordered
  rw [List.getElem?_map,List.getElem?_eq_getElem (show i.val < b.reps.length by rw [b.length]; exact i.isLt),
    Option.map_some,List.getElem?_eq_getElem (by simpa only [List.length_finRange] using i.isLt),
    List.getElem_finRange] at h
  exact Option.some.inj h

end Board

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
