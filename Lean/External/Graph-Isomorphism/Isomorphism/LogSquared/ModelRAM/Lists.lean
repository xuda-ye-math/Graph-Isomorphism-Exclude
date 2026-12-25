module

public import Isomorphism.LogSquared.ModelRAM.Closure

@[expose] public section

/-! # Transporting whole ordered lists between the two encodings -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

variable {u : α → Format} {m : α → ℕ} {d : α → Presentation}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)} {x y : ∀ i, (d i).G}

variable {l : ∀ i, List (d i).G}

theorem CoordinateTable.toPerms (w : CoordinateTable Γ u m d r)
    (v : Archive.Visible Γ (fun i g => (u i).matrix ((r i).matrix g)) l) :
    PermList Γ (fun i => (l i).map (d i).act) := by
  let n := fun i => (l i).length
  have t : Grid (Γ.bindFin n) (fun z => u z.1) (fun z => m z.1)
      (fun z => (r z.1).matrix ((l z.1).get z.2)) := v.entries
  have g := CoordinateTable.permutation (Γ := Γ.bindFin n)
    (u := fun z => u z.1) (m := fun z => m z.1) (d := fun z => d z.1)
    (r := fun z => r z.1) (x := fun z => (l z.1).get z.2) (w.lift n) t
  exact Atom.Probe.mapTables (l := l) (n := fun i => (d i).n)
    (fun i => (d i).act) v.count g

theorem CoordinateTable.fromPerms (w : CoordinateTable Γ u m d r)
    (h : PermList Γ (fun i => (l i).map (d i).act)) :
    Archive.Visible Γ (fun i g => (u i).matrix ((r i).matrix g)) l := by
  let n := fun i => (l i).length
  have t := Atom.Probe.entries (l := l) (n := fun i => (d i).n)
    (f := fun i => ⇑(d i).act) h w.rows.count
  have g := CoordinateTable.recover (Γ := Γ.bindFin n)
    (u := fun z => u z.1) (m := fun z => m z.1) (d := fun z => d z.1)
    (r := fun z => r z.1) (x := fun z => (l z.1).get z.2) (w.lift n) t
  exact Archive.visible (h.count.congr fun _ => List.length_map _) g

end GI.LogSquared.Wide.Wire.ModelPlay
end
