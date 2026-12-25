module

public import Isomorphism.LogSquared.ProjectionRAM.Shown
public import Isomorphism.First.Quartic.Projection.Inflation.Chief.Table

@[expose] public section

/-! # Compute the orbit at an arbitrary index of the small factor -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.Faithful.Layer GI.Simple GI.Tables.Fixed
open GI.Enumeration.Inflation (orderPower)
open GI.RAM.QuarticProjection.SingleExponential.Chief (SectionData ready Case)
open GI.RAM.QuarticProjection.Inflation.Chief (View)
open GI.RAM.First.Affine.Chart
namespace Selected
variable {x : α → Case}
open GI.Tables.Label.Columns
namespace Shown
variable (h : Shown Γ x)
include h

theorem orbit (hs : ∀ i, (x i).small) (u : ∀ i, Fin (x i).seed.order)
    (hu : Num Γ (fun i => (u i).val)) :
    LocalRows.Read Γ (fun i => Tags.letters (x i).w (x i).seed)
      (fun i => (x i).B.cover.generators.map (x i).B.cover.project)
      (fun i => tag ⟨0,(x i).seed.positive⟩ (u i)) := by
  have r := h.numbered hs
  refine ⟨r.count,tagged r.order (fun i => ⟨0,(x i).seed.positive⟩) (Num.const Γ 0) u hu,?_⟩
  let l := fun i => (x i).t.J.cover.generators
  let f := fun i => ⇑(x i).t.J.cover.group.subtype
  let m := fun i => (l i).length
  have y := Atom.Probe.entries (l := l) (f := f) h.gens h.size
  have z := (r.liftFin m).table (fun a => (l a.1).get a.2) y
  have v := Atom.Probe.mapTables (l := l)
    (fun i => ⇑(GI.RAM.QuarticProjection.Inflation.Chief.points (x i).context).toPerm)
    (Atom.Probe.count (l := l) (f := f) h.gens) z
  apply Word.congr v
  intro i
  dsimp only
  erw [List.map_map]
  rfl

end Shown
end Selected

end GI.LogSquared.ProjectionRAM
end
