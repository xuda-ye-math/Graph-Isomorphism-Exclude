module

public import GIMachine.First.Restrict.Keep
public import GIMachine.First.Image.Conditional
public import GIReduce.Bound.Height.Rows.Numbering

@[expose] public section

/-!
# Unary columns of an ordered family of symbols

A column stores one natural number for each member of a list. Adding
a dependent finite index expands each row in order. The extraction
lemma follows the same deduplicated ranking as the ordinary frame.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary

def column {X : Type} (l : List X) (f : X → ℕ) := fields (l.map f)

theorem read {X : Type} [DecidableEq X] {l : List X} (f : X → ℕ)
    (hd : l.Nodup) (ha : ∀ x, x ∈ l) (x : X) :
    field (column l f) ((GI.Faithful.Rows.rank l ha x).val) = f x := by
  change field (fields (l.map f)) (l.dedup.idxOf x) = _
  rw [List.dedup_eq_self.mpr hd]
  have h := List.idxOf_lt_length_of_mem (ha x)
  rw [field_fields _ _ (by rw [List.length_map]; exact h),List.getElem_map,
    List.getElem_idxOf h]

theorem sigma_length {X : Type} (l : List X) (n : X → ℕ) :
    (l.sigma fun x => List.finRange (n x)).length =
      ∑ i : Fin l.length, n (l.get i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sigma_cons,List.length_append,List.length_map,List.length_finRange,ih]
    exact (Fin.sum_univ_succ (fun i : Fin (l.length+1) => n ((a :: l).get i))).symm

theorem sigma_column {X : Type} (l : List X) (n : X → ℕ)
    (f : (Σ x, Fin (n x)) → ℕ) :
    column (l.sigma fun x => List.finRange (n x)) f =
      l.flatMap fun x => (List.finRange (n x)).flatMap fun i => Codec.nat.put (f ⟨x,i⟩) := by
  simp only [column,fields,List.sigma,List.flatMap_map,List.flatMap_assoc]

theorem filter_column {X : Type} (l : List X) (p : X → Bool) (b : Bool) (f : X → ℕ) :
    column (l.filterMap fun a => if h : p a = b then some (⟨a,h⟩ : {a // p a = b}) else none)
      (fun a => f a.val) =
      l.flatMap fun a => if p a = b then Codec.nat.put (f a) else [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a = b
    · simp only [List.filterMap_cons,h,dite_true,ite_true,List.flatMap_cons,← ih]
      rfl
    · simp only [List.filterMap_cons,h,dite_false,ite_false,List.flatMap_cons,List.nil_append]
      exact ih

variable {α : Type} {Γ : Formula.Context α}

theorem tabulate {n : α → ℕ} (hn : Num Γ n) (f : ∀ i, Fin (n i) → Bits)
    (hf : Word (Γ.bindFin n) (fun z => f z.1 z.2)) :
    Word Γ (fun i => (List.finRange (n i)).flatMap (f i)) := by
  apply (Word.tabulateFin hn (f := f) hf).congr
  intro i
  rw [List.ofFn_eq_map,List.flatMap_def]

theorem filtered {p : α → Prop} [∀ i, Decidable (p i)] {n : α → ℕ}
    (hp : Num Γ (fun i => bit (p i))) (hn : Num Γ n) :
    Word Γ (fun i => if p i then Codec.nat.put (n i) else []) := by
  apply (Word.iteEq hp (Num.const _ 1) hn.put (Word.const _ [])).congr
  intro i
  simp only [bit_eq]

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
