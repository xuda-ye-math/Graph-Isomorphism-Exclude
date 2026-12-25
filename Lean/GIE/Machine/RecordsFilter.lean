module

public import GIE.Machine.Records
public import GIMachine.First.Image.Conditional

@[expose] public section

/-! # Filtering a variable list by a test on its occurrence numbers -/

noncomputable section
namespace GIE.Wire

open GI GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Labels GI.RAM.First.Image
open scoped Classical

def select {A : Type} {n : ℕ} (v : Fin n → A) (P : Fin n → Prop) :=
  (List.ofFn (fun j => if P j then [v j] else [])).flatten

theorem select_count {A : Type} {n : ℕ} (v : Fin n → A) (P : Fin n → Prop) :
    (select v P).length = ∑ j, bit (P j) := by
  rw [select,List.length_flatten,List.map_ofFn,Fin.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

theorem select_code {A : Type} {n : ℕ} (f : A → Bits) (v : Fin n → A) (P : Fin n → Prop) :
    (select v P).flatMap (frame ∘ f) =
      (List.ofFn (fun j => if P j then frame (f (v j)) else [])).flatten := by
  rw [select,List.flatten_eq_flatMap,List.flatMap_assoc,List.flatMap_def,List.map_ofFn]
  congr 2
  funext i
  by_cases h : P i <;> simp [h]

variable {α : Type} {Γ : Context α} {A : α → Type} {f : ∀ i, A i → Bits}

theorem Records.select {n : α → ℕ} {v : ∀ i, Fin (n i) → A i} {P : ∀ i, Fin (n i) → Prop}
    (hn : Num Γ n)
    (hv : Word (Γ.bindFin n) (fun z => f z.1 (v z.1 z.2)))
    (hp : Num (Γ.bindFin n) (fun z => bit (P z.1 z.2))) :
    Records Γ f (fun i => Wire.select (v i) (P i)) := by
  have hc := hn.sumFin (f := fun i j => bit (P i j)) hp
  have w := Word.iteEq hp (Num.const _ 1) (hv.length.put.append hv) (Word.const _ [])
  have d := Word.tabulateFin hn (f := fun i j => if P i j then frame (f i (v i j)) else [])
    (w.congr fun z => by simp only [bit_eq]; rfl)
  apply (hc.put.append d).congr
  intro i
  rw [records,select_count,select_code]

end GIE.Wire
