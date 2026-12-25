module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightTable

@[expose] public section

/-! # Compute the list of projected generators without reordering or deduplication -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

namespace CutRow
variable {b : α → CutRow}


open GI.Position.Equalizer GI.Position.WreathAction

attribute [local instance] upper_finite

abbrev projectedRows (v : CutRow) :=
  projectedList v.a.D v.a.embedFixed v.k v.s v.generated

theorem projectList {G K : α → Type} {n : α → ℕ} (l : ∀ i, List (G i))
    (f : ∀ i, G i → Perm (n i)) (q : ∀ i, G i → K i) (u : ∀ i, K i → Perm (n i))
    (hn : Num Γ n) (rows : PermList Γ (fun i => (l i).map (f i)))
    (read : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ g : ∀ i, G (e i), Scan.Table Δ (fun i => f (e i) (g i)) →
        Scan.Table Δ (fun i => u (e i) (q (e i) (g i)))) :
    PermList Γ (fun i => ((l i).map (q i)).map (u i)) := by
  have m := Atom.Probe.count (l := l) (f := f) rows
  have t := Atom.Probe.entries (l := l) (f := f) rows hn
  have inc : Inclusion Γ (Γ.bindFin fun i => (l i).length) Sigma.fst :=
    ⟨some,fun _ _ => rfl⟩
  have w := read inc (fun z => (l z.1).get z.2) t
  have v := Atom.Probe.mapTables (l := l) (fun i => u i ∘ q i) m w
  exact v.congr fun _ => congrArg (Codec.permutation _).list.put List.map_map.symm

theorem ScanCut.lightGenerators (h : ScanCut Γ b) :
    PermList Γ (fun i => (b i).projectedRows.map (b i).lightAct) :=
  projectList (fun i => (b i).lifts) (fun i => ⇑((b i).u.comp (b i).H.subtype))
    (fun i => ⇑(b i).imageMap) (fun i => ⇑(b i).lightAct) h.names.total h.lifted
    (fun inc => (h.toDisplay.pull inc).lightTable)

end CutRow
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
