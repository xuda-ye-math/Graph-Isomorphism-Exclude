module

public import Isomorphism.LogSquared.ModelRAM.Unitary

@[expose] public section

/-! # Commutators and exact derived-subgroup generation -/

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

open scoped commutatorElement

theorem CoordinateTable.derive (w : CoordinateTable Γ u m d r)
    (H : ∀ i, Subgroup (d i).G) (s : ∀ i, CoverTable (H i))
    (h : CoordinateTable Γ u m (fun i => (d i).inside (H i) (s i))
      (fun i => (r i).inside (H i) (s i))) :
    let D := fun i => ⁅H i,H i⁆
    let v := fun i => (d i).table.derive (s i)
    CoordinateTable Γ u m (fun i => (d i).inside (D i) (v i))
      (fun i => (r i).inside (D i) (v i)) := by
  let l := fun i => (s i).rows.map fun x => x.val
  have a : Archive.Visible Γ (fun i x => (u i).matrix ((r i).matrix x)) l := by
    apply Archive.Records.congr h.rows
    intro i
    simp only [l,List.map_map]
    rfl
  have g := w.toPerms (l := l) a
  let gen := fun i => (s i).rows.flatMap fun x => (s i).rows.map fun y => ⁅x.val,y.val⁆
  have p : PermList Γ (fun i => (gen i).map (d i).act) := by
    apply Word.congr (g.commutators g w.rows.count)
    intro i
    simp only [NormalList.commutators,l,gen,List.map_flatMap,List.flatMap_map,
      List.map_map,Function.comp_def,map_commutatorElement]
  have e (i) : listGroup (gen i) = ⁅H i,H i⁆ := by
    rw [Subgroup.commutator_def]
    unfold listGroup
    congr 1
    ext g
    simp only [gen,Set.mem_ofPred_eq,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨x,_,y,_,rfl⟩
      exact ⟨x,x.property,y,y.property,rfl⟩
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨⟨x,hx⟩,(s i).all _,⟨y,hy⟩,(s i).all _,rfl⟩
  exact w.generate (fun i => ⁅H i,H i⁆) gen e p

end GI.LogSquared.Wide.Wire.ModelPlay
end
