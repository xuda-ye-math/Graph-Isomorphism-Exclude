module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Links

@[expose] public section

/-! # Use the two membership tests at each successive subgroup inclusion -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCosetPlay
open GI.LogSquared.Wide.Wire.CosetPlay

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

namespace Ladder
abbrev steps (t : Tag) := links t.blank.P.tree.chain
abbrev index (t : Tag) := Fin (steps t).length
abbrev edge (t : Tag) (j : index t) := (steps t).get j

structure Access (Γ : Formula.Context α) (t : α → Tag) : Prop where
  depth : Num Γ (fun i => (steps (t i)).length)
  low : Readable (Γ.bindFin (fun i => (steps (t i)).length))
    (fun i => inner (t i.1) (edge (t i.1) i.2).low)
  high : Readable (Γ.bindFin (fun i => (steps (t i)).length))
    (fun i => inner (t i.1) (edge (t i.1) i.2).high)

variable {t : α → Tag}

theorem schedule (a : Access Γ t) : Word Γ (fun i => plan (t i).blank.T) := by
  let n := fun i => (steps (t i)).length
  let e := fun i : Σ i, Fin (n i) => edge (t i.1) i.2
  have u := above a.low (fun i => (e i).high)
    (fun i => (t i.1).blank.P.image) (fun i => (e i).le) a.high
  apply (Restrict.flatMap_word (l := fun i => steps (t i))
    (f := fun i => frame (t i).blank.P.listing (t i).blank.P.image)
    a.depth (Fields.frame_word u)).congr
  exact fun i => (flatten (t i).blank.P.listing (t i).blank.P.image
    (t i).blank.P.listing.card (t i).blank.P.tree.chain).symm

theorem ready (h : TagData Γ t) (s : Screen Γ t)
    (r : Readable Γ (fun i => leaf (t i)))
    (point : Num Γ (fun i => (t i).S.point.val))
    (a : Access Γ t) : Profile Γ t :=
  profile h s r point (schedule a)

end Ladder

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
