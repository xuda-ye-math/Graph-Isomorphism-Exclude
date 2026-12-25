module

public import Isomorphism.LogSquared.PartitionRAM.Column

@[expose] public section

/-! # List the isolated generators in block order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.PartitionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.FrameTable GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide

open GI.Quartic.OrdinaryRAM.Regular.Layers.Visible
open GI.Service

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ} {x : ∀ i, Faithful.Input (d i)}

variable (hd : ∀ i, 5 ≤ d i) (hx : ∀ i, 1 < (x i).degree)
    (hw : Word Γ (fun i => (x i).payload.encode))
local notation "term" => (fun i => Faithful.terminal (hd i) (x i) (hx i))
include hw

theorem blocks : PermList Γ (fun i => Promotion.blocks (term i)) := by
  let m := fun i => (term i).m
  have hn : Num Γ (fun i => (x i).degree) := (First.Labels.readNat hw).1
  have hk := Promotion.labels (x := x) hd hx hw
  have hm : Num Γ m := slots (o := fun i => (term i).cell) hk
  have hr := kernel (x := x) hd hx hw
  let row := fun i (a : Fin (m i)) => ((term i).singleGens a).map (term i).extended.subtype
  have hc : PermList (Γ.bindFin m) (fun z => row z.1 z.2) :=
    column (Γ := Γ.bindFin m) (d := fun z => d z.1) (x := fun z => x z.1)
      (t := fun z => term z.1) (hn.liftFin m) (hk.liftFin m) (hr.liftFin m)
      Sigma.snd (Num.finIndex Γ m)
  apply PermList.build
  · apply (hm.mul hr.count).congr
    intro i
    simp only [m,Promotion.kernel,Promotion.blocks,List.length_map,Terminal.allGens,
      List.length_flatMap,Terminal.single_length,List.map_const',List.sum_replicate,
      List.length_finRange,smul_eq_mul]
  apply (Word.tabulateFin hm
    (f := fun i a => (row i a).flatMap (Codec.permutation (x i).degree).put) hc.data).congr
  intro i
  simp only [List.ofFn_eq_map,← List.flatMap_def,row,Promotion.blocks,Terminal.allGens,
    List.map_flatMap,List.flatMap_assoc,List.flatMap_map]
  rfl

end GI.LogSquared.PartitionRAM
end
