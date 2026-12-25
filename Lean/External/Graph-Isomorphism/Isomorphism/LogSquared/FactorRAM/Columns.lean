module

public import Isomorphism.LogSquared.FactorRAM.Point

@[expose] public section

/-! # Pairing the two natural actions on a common extension -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.FactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.Cascade (allowance capacity)

open GI.RAM.First.Direct GI.RAM.First.Direct.Coordinate
open GI.Tables.Fixed.Joint

variable {d s : α → ℕ} {H : α → Type} [∀ i, Group (H i)]
    {u : ∀ i, Joint.Section (d i) (s i) (H i)}

theorem pairedColumns (size : Num Γ s) (z : ∀ i, Column (u i))
    (ext : Scan.Batch Γ (fun i => (u i).extension.gens.map
      (fun g => ((u i).base.action g.val.1.val,(u i).base.action g.val.2.val))))
    (hn : Num Γ (fun i => (z i).n)) (run : Direct.Coordinate.Action Γ u (fun i => (z i).points)) :
    Scan.Batch Γ (fun i => pairs (u i) (z i).labels) := by
  let l := fun i => (u i).extension.gens
  let k := fun i => (l i).length
  let left := fun i (g : (u i).pairs) => (u i).base.action g.val.1.val
  let right := fun i (g : (u i).pairs) => (u i).base.action g.val.2.val
  have a : Image.PermList Γ (fun i => (l i).map (left i)) := by
    apply Word.congr (Extension.left size size ext)
    intro i
    simp only [List.map_map,Function.comp_def]
    rfl
  have b : Image.PermList Γ (fun i => (l i).map (right i)) := by
    apply Word.congr (Extension.right size size ext)
    intro i
    simp only [List.map_map,Function.comp_def]
    rfl
  let g := fun t : Σ i, Fin (k i) => (l t.1).get t.2
  have h₁ := run k (fun t => (g t).val.1) (Atom.Probe.entries (l := l) (f := left) a size)
  have h₂ := run k (fun t => (g t).val.2) (Atom.Probe.entries (l := l) (f := right) b size)
  have hk := Atom.Probe.count (l := l) (f := left) a
  have localAction := both (Γ := Γ.bindFin k) (fun t => z t.1) (hn.liftFin k) g h₁ h₂
  let images := fun i => (z i).labels.points.toPerm
  have all := Atom.Probe.mapTables (l := l) (fun i => images i) hk localAction
  exact Extension.paired l left (fun i => images i) size ((Num.const Γ 2).mul hn) a all

end GI.LogSquared.Wide.Wire.FactorPlay
end
