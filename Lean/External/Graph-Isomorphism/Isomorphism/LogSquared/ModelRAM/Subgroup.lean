module

public import Isomorphism.LogSquared.ModelRAM.Lists

@[expose] public section

/-! # Computing generated subgroups as new faithful matrix presentations -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

def Presentation.inside (b : Presentation) (H : Subgroup b.G) (l : CoverTable H) :
    Presentation := ⟨H,inferInstance,inferInstance,l⟩

def RepresentationOf.inside {b : Format} {k : ℕ} {a : Presentation}
    (r : RepresentationOf b k a) (H : Subgroup a.G) (l : CoverTable H) :
    RepresentationOf b k (a.inside H l) :=
  ⟨r.matrix.comp H.subtype,fun _ _ h => Subtype.ext (r.inj h)⟩

variable {u : α → Format} {m : α → ℕ} {d : α → Presentation}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)} {x y : ∀ i, (d i).G}

theorem CoordinateTable.inside (w : CoordinateTable Γ u m d r)
    (H : ∀ i, Subgroup (d i).G) (l : ∀ i, CoverTable (H i))
    (p : PermList Γ (fun i => (l i).rows.map fun x => (d i).act x.val)) :
    CoordinateTable Γ u m (fun i => (d i).inside (H i) (l i))
      (fun i => (r i).inside (H i) (l i)) := by
  let a := fun i => (l i).rows.map (fun x => x.val)
  have h : PermList Γ (fun i => (a i).map (d i).act) := by
    apply Word.congr p
    intro i
    simp only [a,List.map_map,Function.comp_def]
  refine ⟨w.space,?_⟩
  apply Archive.Records.congr (w.fromPerms (l := a) h)
  intro i
  dsimp only [a]
  rw [List.map_map]
  rfl

theorem CoordinateTable.generate (w : CoordinateTable Γ u m d r)
    (H : ∀ i, Subgroup (d i).G) (l : ∀ i, List (d i).G) (e : ∀ i, listGroup (l i) = H i)
    (p : PermList Γ (fun i => (l i).map (d i).act)) :
    let z := fun i => (d i).table.generate (l i) (H i) (e i)
    CoordinateTable Γ u m (fun i => (d i).inside (H i) (z i))
      (fun i => (r i).inside (H i) (z i)) :=
  w.inside H _ (subgroup_rows (d := d) H l e w.rows.count p)

end GI.LogSquared.Wide.Wire.ModelPlay
end
