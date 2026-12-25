module

public import Isomorphism.First.Quartic.Ordinary.RowSlice.Common

@[expose] public section

/-!
# Lifting the new top to a preimage panel

Use the chosen lift of each new top generator and append the kernel
of the original action. The resulting list is restricted to the
subgroup and compressed before any of its columns is used.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

open GI.Faithful.Ordinary.Frame GI.Simple RowFocus
open GI.Height GI.Height.Alignment
open GI.RAM.Quartic.Aligned.Common (reduced_list subgroup_list)

variable {α : Type} {Γ : Formula.Context α} {d m s k n : α → ℕ}
    {G Q : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)]
    {D : ∀ i, Linked.Window (Q i) (k i) (n i)}
    (P : ∀ i, Linked.Panel (D i) (G i))
    (M : ∀ i, Numbered (d i) (m i) (G i))
    (N : ∀ i, Numbered (d i) (s i) (Q i))
    (U : ∀ i, Subgroup (Q i)) (R : ∀ i, Numbered (d i) (s i) (U i))
    (ht : Column Γ M (fun i => (N i).action.comp (P i).top))
    (hr : PermList Γ (fun i => (R i).gens.map ((N i).action.comp (U i).subtype)))
include ht hr

theorem lifts :
    PermList Γ (fun i => ((P i).preimageGens (M i) (N i) (U i) (R i)).map
      (M i).action) := by
  have first := Column.liftList M N (fun i => (P i).top) ht
    (fun i => (U i).subtype) (fun i => (R i).gens) hr
  have last := Affine.TopOnly.Columns.kernel (fun i => (M i).action) (fun i => (N i).action)
    (fun i => (P i).top) (fun i => (M i).gens) ht.degree ht.size ht.source ht.image
  apply Word.congr (first.append last)
  intro i
  simp only [Linked.Panel.preimageGens,Linked.Panel.topLifts,List.map_append,List.map_map]
  rfl

theorem reduced :
    PermList Γ (fun i => ((P i).preimageNumbered (M i) (N i) (U i) (R i)).gens.map
      ((M i).action.comp ((U i).comap (P i).top).subtype)) := by
  apply Word.congr ((lifts P M N U R ht hr).compressed ht.degree)
  intro i
  apply congrArg (Codec.permutation _).list.put
  let V := (M i).subgroup _ _
    ((P i).preimageGens_eq (M i) (N i) (U i) (R i))
  exact (congrArg compressGenerators (subgroup_list _ _ _ _).symm).trans
    (reduced_list V V.action V.injective).symm

theorem preimage (ha : Column Γ M (fun i => (P i).action)) :
    let B := fun i => (P i).preimageNumbered (M i) (N i) (U i) (R i)
    Column Γ B (fun i => ((N i).action.comp (U i).subtype).comp
      ((P i).preimage (U i)).top) ∧
    Column Γ B (fun i => ((P i).preimage (U i)).action) := by
  let L := fun i => ((P i).preimageNumbered (M i) (N i) (U i) (R i)).gens
  let v := fun i => ((U i).comap (P i).top).subtype
  have hw := reduced P M N U R ht hr
  exact ⟨⟨ht.degree,ht.size,hw,ht.after L v hw⟩,
    ⟨ha.degree,ha.size,hw,ha.after L v hw⟩⟩

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

