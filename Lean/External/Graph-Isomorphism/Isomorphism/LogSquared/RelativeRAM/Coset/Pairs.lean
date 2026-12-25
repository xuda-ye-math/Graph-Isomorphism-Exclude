module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Action

@[expose] public section

/-! # Retain the ambient generator order when writing the quotient header -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCosetPlay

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
variable {d : α → Domain}
namespace Readable
variable (h : Readable Γ d)
include h

variable {H : α → Type} [∀ i, Group (H i)] {s b : α → ℕ}
    (R : ∀ i, Numbered (b i) (s i) (H i))
    (f : ∀ i, H i →* (d i).G)
    (hs : Num Γ s)
    (w : Scan.Batch Γ (fun i => (R i).gens.map (fun g =>
      ((R i).action g,(d i).act (f i g)))))
include hs w

theorem batch : Scan.Batch Γ (fun i => columns (R i) ((d i).S.action (d i).D (f i))) := by
  let s₀ := fun i => (R i).gens
  let g := fun i a => (d i).act (f i a)
  have a : PermList Γ (fun i => (s₀ i).map (R i).action) := by
    apply Word.congr (First.Direct.Extension.left hs h.size w)
    intro i
    simp only [List.map_map]
    rfl
  have b : PermList Γ (fun i => (s₀ i).map (g i)) := by
    apply Word.congr (First.Direct.Extension.right hs h.size w)
    intro i
    simp only [List.map_map]
    rfl
  apply First.Direct.Extension.paired s₀ (fun i => (R i).action)
    (fun i => ((d i).S.action (d i).D (f i)).toPerm) hs h.count a
  have hn := Atom.Probe.count (l := s₀) (f := g) b
  apply Atom.Probe.mapTables _ hn
  exact (h.lift (fun i => (s₀ i).length)).column (fun i => f i.1)
    (fun i => (s₀ i.1).get i.2) (Atom.Probe.entries (l := s₀) (f := g) b h.size)

theorem header_word :
    Word Γ (fun i => header (R i) ((d i).S.action (d i).D (f i))) :=
  hs.put.append (h.count.put.append (h.batch R f hs w))

end Readable

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
