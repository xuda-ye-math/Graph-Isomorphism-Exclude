module

public import Isomorphism.LogSquared.WideRAM.OrbitRow

@[expose] public section

/-!
# Computing the auxiliary permutation without a change of numbering
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

variable {j : ∀ i, Internal (d i)}

open GI.RAM.First.Quartic.Inflation.Plan (view view_act)
open GI.RAM.First.Atom

open GI.RAM.First.Atom.Rename (Row)

theorem ordered_blocks {n : ℕ} (x : Internal n) :
    (Origin.blocks x).points.map (Origin.reindex x) = List.finRange (Origin.count x) := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_finRange]; rfl
  intro k h _
  rw [List.getElem_map,List.getElem_finRange]
  exact (Origin.reindex x).apply_symm_apply ⟨k,by simpa only [List.length_map,Origin.count] using h⟩

theorem orbit_act {n : ℕ} (x : Internal n) (g : x.cover.group) (y : Fin x.degree) :
    Origin.visible x g (Origin.reindex x (Quotient.mk _ y)) =
      Origin.reindex x (Quotient.mk _ (x.cover.group.subtype g y)) := by
  change Origin.reindex x ((Origin.blocks x).action.toPerm g
    ((Origin.reindex x).symm (Origin.reindex x (Quotient.mk _ y)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem orbit_list (s : ∀ i, List (j i).cover.group)
    (hn : Num Γ (fun i => (j i).degree))
    (hs : PermList Γ (fun i => (s i).map (j i).cover.group.subtype))
    (hm : Num Γ (fun i => Origin.count (j i)))
    (hp : Word Γ (fun i => orbitRow (j i))) :
    PermList Γ (fun i => (s i).map (Origin.visible (j i))) := by
  let label := fun i (y : Fin (j i).degree) =>
    (Origin.reindex (j i) (Quotient.mk _ y)).val
  have parent : Row Γ label := Row.ofPoints (fun i => view (j i).base) label hp
  refine Rename.lists (B := fun i => (j i).cover.group) s
    (fun i => (j i).cover.group.subtype) (fun i => Origin.visible (j i))
    hn hm hs parent (Row.index hm) (fun _ => Fin.val_injective) ?_ ?_
  · intro i k
    obtain ⟨q,hq⟩ := (Origin.reindex (j i)).surjective k
    obtain ⟨y,rfl⟩ := Quotient.exists_rep q
    exact ⟨y,congrArg Fin.val hq⟩
  · intro i g y k he
    have h : Origin.reindex (j i) (Quotient.mk _ y) = k := Fin.ext he
    rw [← h,orbit_act]

end GI.LogSquared.Wide.Wire
end
