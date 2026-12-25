module

public import Isomorphism.LogSquared.FrameRAM.ShelfView

@[expose] public section

/-! # Test one archive row after verifying that its two positions agree -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Wide.Wire.CoordinatePlay
open Blocks
namespace Shelf

variable {c : α → Book}

variable (h : View Γ c) (g : ∀ i, (c i).H) (r t : ∀ i, Fin (c i).m)
    (hg : Scan.Table Γ (fun i => (c i).perm (g i))) (hr : Num Γ (fun i => (r i).val))
    (ht : Num Γ (fun i => (t i).val)) (hit : ∀ i, (c i).destination (g i) (r i) = t i)
include h hg hr ht hit

theorem View.matches (a : ∀ i, (c i).Item) (ma : ∀ i, a i ∈ (c i).table)
    (hw : Word Γ (fun i => (c i).code (a i))) :
    Num Γ (fun i => bit ((c i).matchAt (g i) (r i) (t i) (a i) = true)) := by
  have key : Word Γ (fun i => Schedule.code (c i).perm (a i).1) :=
    (Replay.leading hw).congr fun _ => by simp only [Book.code,Replay.part_wrap]
  obtain ⟨x,y,s⟩ := Schedule.parts (v := fun i => (c i).perm) (t := fun i => (a i).1) key
  let P := fun i => (a i).1.1 = r i ∧ (a i).1.2.1 = t i
  have p : Num Γ (fun i => bit (P i)) := by
    apply (bit_and (bit_eq_num x hr) (bit_eq_num y ht)).congr
    intro i
    simp only [P,Fin.val_inj]
  apply cases_word (f := fun i => RAM.ones (bit ((c i).matchAt (g i) (r i) (t i) (a i) = true))) p
  · let e := @Subtype.val α P
    have k := h.same (Δ := Γ.reindex e) (e := e) ⟨id,fun _ _ => rfl⟩
      (fun i => (a (e i)).1.2.2) (fun i => g (e i)) (fun i => r (e i)) (fun i => t (e i))
      (Word.reindex s e) (Word.reindex hg e) (hr.reindex e)
      (fun i => by
        have f := (c (e i)).moves _ (ma (e i))
        rw [i.property.1, i.property.2] at f
        exact f) (fun i => hit (e i))
    apply k.congr
    intro i
    simp only [e,Book.matchAt,decide_eq_true_eq,i.property.1,i.property.2,true_and]
  · apply (Num.const _ 0).congr
    intro i
    exact (bit_false (fun he =>
      let q := of_decide_eq_true he
      i.property ⟨q.1,q.2.1⟩)).symm

end Shelf

end GI.LogSquared.FrameRAM
end
