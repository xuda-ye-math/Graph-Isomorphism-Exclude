module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Same

@[expose] public section

/-! # Visible last occurrences in the orbit enumeration -/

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
variable {b : α → Board}
namespace Access
variable (h : Access Γ b)
include h


theorem reps : Archive.Visible Γ (fun i => (b i).code) (fun i => (b i).reps) := by
  let n := fun i => (b i).source.length
  let m := fun z : Σ a, Fin (n a) => n z.1
  have fresh := RelativeCosetPlay.lastRows (fun i => (b i).source) (fun i => (b i).number)
    h.source.count (((h.lift n).lift m).same
      (fun i => (b i.1.1).source.get i.1.2) (fun i => (b i.1.1).source.get i.2)
      (h.source.entries.liftFin m) (h.source.liftFin n).entries)
  let rows := fun i j => if Last.fresh (b i).number (b i).source j then
    [(b i).code ((b i).source.get j)] else []
  apply (Archive.combine rows (Archive.singleton_if h.source.entries fresh) h.source.count).congr
  intro i
  change (List.finRange (n i)).flatMap (rows i) = (b i).reps.map (b i).code
  rw [Board.reps,Last.keep,List.map_flatten,List.map_ofFn,List.flatMap_def,← List.ofFn_eq_map]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply,Last.row,rows]
  split <;> rfl

theorem count : Num Γ (fun i => (b i).count) :=
  h.reps.count.congr fun i => (b i).length

theorem rep (j : ∀ i, (b i).index) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (b i).code ((b i).rep (j i))) :=
  h.reps.get (fun i => Fin.cast (b i).length.symm (j i)) hj

end Access

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
