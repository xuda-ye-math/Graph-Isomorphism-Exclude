module

public import Isomorphism.LogSquared.FrameRAM.ShelfFetch

@[expose] public section

/-! # Distinguish an empty constraint list from a failed comparison -/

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

def Book.fits (c : Book) (r t : Fin c.m) : Bool :=
  decide (c.P.copies r = c.P.copies t ∧ c.P.width r = c.P.width t ∧
    c.P.degree r = c.P.degree t ∧ c.P.left r = c.P.right t)

variable (h : View Γ c) (g : ∀ i, (c i).H) (r : ∀ i, Fin (c i).m)
    (hg : Scan.Table Γ (fun i => (c i).perm (g i))) (hr : Num Γ (fun i => (r i).val))
include h hg hr

theorem View.tests :
    Archive.Visible Γ (fun i => (c i).reply)
      (fun i => test (c i).D (c i).P (c i).table (g i) (r i)) := by
  let t := fun i => (c i).destination (g i) (r i)
  have inc : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  have ht := h.next inc g r hg hr
  have x := h.dims inc r hr
  have y := h.dims inc t ht
  have a : Num Γ (fun i => bit ((c i).fits (r i) (t i) = true)) := by
    apply (bit_and (bit_eq_num x.copies y.copies) (bit_and (bit_eq_num x.width y.width)
      (bit_and (bit_eq_num x.degree y.degree) (bit_eq_num x.left y.right)))).congr
    intro i
    simp only [Book.fits,decide_eq_true_eq,Function.id_def]
  let P := fun i => (c i).P.run (r i) (t i) = true
  apply cases_word (P := P) (x.run y)
  · let e := @Subtype.val α P
    have w := (h.pull (Δ := Γ.reindex e) (e := e) ⟨id,fun _ _ => rfl⟩).fetchAt
      (fun i => g (e i)) (fun i => r (e i)) (fun i => t (e i))
      (Word.reindex hg e) (hr.reindex e) (ht.reindex e) (fun _ => rfl) (fun i => i.property)
    apply Word.congr (Archive.single (f := id) w)
    intro i
    have hi := i.property
    simp only [P,t,Book.destination] at hi
    simp only [test,ite_eq_left hi,List.map_singleton]
    rfl
  · let e := @Subtype.val α (fun i => ¬ P i)
    have b := Archive.singleton_if (Word.bit (Γ.reindex e) false) (bit_not (a.reindex e))
    apply Word.congr b
    intro i
    have hi := i.property
    simp only [P,t,Book.destination] at hi
    by_cases f : (c i.val).fits (r i.val) (t i.val)
    · simp only [Book.fits,t,Book.destination] at f
      simp only [test,ite_eq_right hi,e,Book.fits,t,Book.destination,f]
      rfl
    · simp only [Book.fits,t,Book.destination] at f
      simp only [test,ite_eq_right hi,e,Book.fits,t,Book.destination,f]
      rfl

end Shelf

end GI.LogSquared.FrameRAM
end
