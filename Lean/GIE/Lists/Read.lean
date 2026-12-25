module

public import GIE.Lists.Matching

@[expose] public section

/-! # Computing comparison rows from the complete table at the next depth -/

noncomputable section
namespace GIE.Lists

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure

namespace Index

variable {T : ∀ i, Index (m i) (b i)}

def word (T : Index v d) :=
  pair (mask T.used) (grid fun i j => Candidate.record (T.data i j))

structure Visible (Γ : Context α) {m b : α → ℕ} (T : ∀ i, Index (m i) (b i)) : Prop where
  used : Mask Γ (fun i => (T i).used)
  data : Grid Γ (fun i x y => Candidate.record ((T i).data x y))

theorem read (w : Word Γ (fun i => (T i).word)) : Visible Γ T :=
  ⟨(readPair w).1,(readPair w).2⟩

namespace Visible

theorem write (h : Visible Γ T) : Word Γ (fun i => (T i).word) :=
  writePair h.used h.data

theorem lift (h : Visible Γ T) (k : α → ℕ) :
    Visible (Γ.bindFin k) (fun z => T z.1) := ⟨h.used.lift k,h.data.lift k⟩

variable {j : ∀ i, Fin (m i)}

theorem ref_num (h : Visible Γ T) (hm : Num Γ m) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((T i).ref (j i)).val) := by
  apply Machine.first_num (Q := fun i => (T i).hit (j i)) _ hm
  have u := Num.finIndex Γ m
  have e := hj.liftFin m
  have a := h.lift m
  exact (Truth.same (x := fun z => j z.1) (y := Sigma.snd) e u).either
    ((a.used.get (x := Sigma.snd) u).both (Candidate.absent (r := fun z : Pos m =>
      (T z.1).data z.2 (j z.1)) (a.data.get (x := Sigma.snd) (y := fun z => j z.1) u e)).neg)

theorem row_word (h : Visible Γ T) (hm : Num Γ m) (hb : Num Γ b)
    (hj : Num Γ (fun i => (j i).val)) {w : α → ℕ}
    (hw : Word Γ (fun i => Binary.code (w i))) :
    Word Γ (fun i => ((T i).row (j i) (w i)).encode) := by
  have u := h.ref_num (j := j) hm hj
  have a := h.data.get (x := fun i => (T i).ref (j i)) (y := j) u hj
  obtain ⟨r,v⟩ := Solvable.parts (fun i => MonoidHom.id (Maps (b i)))
    (fun i => (T i).data ((T i).ref (j i)) (j i)) hb a
  exact ReadRow.write (r := fun i => (T i).row (j i) (w i))
    ⟨u.put,hw,Word.congr r fun i => by simp [row],v⟩

theorem weight_word {P : α → Prop} (p : Truth Γ P) :
    Word Γ (fun i => Binary.code (weight (P i))) := by
  apply cases_word p
  · exact (Word.const _ (Binary.code 1)).congr fun i => by simp [weight,i.property]
  · exact (Word.const _ (Binary.code 0)).congr fun i => by simp [weight,i.property]

theorem batch_word (h : Visible Γ T) (hm : Num Γ m) (hb : Num Γ b)
    {A : ∀ i, Fin (m i) → Prop} (a : Mask Γ A) :
    ReadList Γ (fun i => (T i).batch (A i)) := by
  have w := (h.lift m).row_word (m := next m) (j := Sigma.snd) (hm.liftFin m) (hb.liftFin m)
    (Num.finIndex Γ m) (w := fun z : Pos m => weight (A z.1 z.2))
    (weight_word (P := fun z : Pos m => A z.1 z.2) ((a.lift m).get (x := Sigma.snd) (Num.finIndex Γ m)))
  have v := View.make (a := fun i j => ((T i).row j (weight (A i j))).encode) hm w
  exact Word.congr v fun i => by
    simp [Arrays.code,Wire.records,List.flatMap_def,List.map_ofFn,Function.comp_def,batch]

end Visible
end Index

end GIE.Lists
