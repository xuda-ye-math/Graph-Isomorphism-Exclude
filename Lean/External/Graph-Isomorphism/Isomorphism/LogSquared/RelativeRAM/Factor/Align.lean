module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Orbit

@[expose] public section

/-! # Reusing the ordered alignment program with the actual selected representative -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeFactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeCascade (allowance capacity)

open GI.Graph.FirstPlans.Frame.Layers (legend header alignInput alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

namespace Data
variable (h : Data Γ p y)
include h

theorem size : Num Γ (fun i => (p i).x.s) := h.origin.coords.size

theorem bundle_input : Word Γ (fun i => (Work.pair (p i) (y i)).wire) := by
  have up : Word Γ (fun i => header (p i).x.D.base (y i).layer.action) :=
    h.size.put.append (h.seen.parents.put.append h.seen.induced)
  exact (h.row.put.append (h.right.put.append (up.append (h.labels.append h.source)))).congr
    (fun i => (wire_eq (p i).x.D.base (y i).p (y i).a (Work.right (p i) (y i)) (y i).c).symm)

theorem raw : Word Γ (fun i => (Work.raw (p i) (y i)).encode) := by
  have r := First.Align.Bundle.output_word (z := fun i => Work.pair (p i) (y i)) h.bundle_input
  apply (r.drop (Num.const Γ 1)).congr
  intro i
  rw [Work.out _ _ (h.chosen i)]
  rfl

theorem degree : Num Γ (fun i => (y i).degree) :=
  (h.raw.field (Num.const _ 1)).congr (fun i => by
    rw [First.Blocks.Raw.encode,field_succ,field_zero])

theorem extended : Word Γ (fun i => (Work.raw (p i) (y i)).encode ++ []) :=
  h.raw.congr fun _ => (List.append_nil _).symm

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
