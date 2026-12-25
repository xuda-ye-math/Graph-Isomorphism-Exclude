module

public import GIE.Machine.RecordLists
public import GIMachine.Quartic.Affine.Principal.Bits

@[expose] public section

/-! # Retaining exactly the last occurrence of each distinct row -/

noncomputable section
namespace GIE.Wire

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.RAM.First.Quartic.LabelScheme

variable {α : Type} {Γ : Context α} {A B : α → Type}
  {f : ∀ i, A i → Bits} {l r : ∀ i, List (A i)} {g : ∀ i, B i → Bits}

open scoped Classical
open GI.RAM.First.Quartic.Inflation.Affine.Principal

def last {A : Type} (l : List A) (i : Fin l.length) : Prop :=
  ∀ j : Fin l.length, l.get i = l.get j → j.val ≤ i.val

theorem keep_last {A : Type} [DecidableEq A] (l : List A) :
    select l.get (last l) = l.dedup := by
  induction l with
  | nil => simp [select]
  | cons a l ih =>
    have step (i : Fin l.length) : last (a::l) i.succ ↔ last l i := by
      simp [last,Fin.forall_fin_succ]
    have first : last (a::l) 0 ↔ a ∉ l := by
      simp [last,Fin.forall_fin_succ,List.mem_iff_get,eq_comm]
    rw [List.dedup_cons,← ih]
    simp only [select,List.length_cons,List.ofFn_succ,List.flatten_cons]
    by_cases h : a ∈ l <;> simp [first,h,step]

theorem keep_filter {A : Type} (l : List A) (p : A → Prop) [DecidablePred p] :
    select l.get (fun i => p (l.get i)) = l.filter (fun x => decide (p x)) := by
  induction l with
  | nil => simp [select]
  | cons a l ih =>
    rw [List.filter_cons,← ih]
    simp only [select,List.length_cons,List.ofFn_succ,List.flatten_cons]
    by_cases h : p a <;> simp [h]

theorem Records.filter (h : Records Γ f l) (p : ∀ i, A i → Prop) [∀ i, DecidablePred (p i)]
    (hp : Num (Γ.bindFin fun i => (l i).length)
      (fun z => bit (p z.1 ((l z.1).get z.2)))) :
    Records Γ f (fun i => (l i).filter (fun x => decide (p i x))) := by
  have r := Records.select (f := f) (v := fun i => (l i).get)
    (P := fun i j => p i ((l i).get j)) h.count h.entries hp
  exact Word.congr r fun i => congrArg (records _) (keep_filter _ _)

theorem Records.dedup [∀ i, DecidableEq (A i)] (h : Records Γ f l)
    (inj : ∀ i, Function.Injective (f i)) :
    Records Γ f (fun i => (l i).dedup) := by
  let n i := (l i).length
  let k := fun z : Σ i, Fin (n i) => n z.1
  let Δ := Γ.bindFin n
  have e := equal_num (h.entries.liftFin k) (h.liftFin n).entries
  have le := (Num.finIndex Δ k).iteLe ((Num.finIndex Γ n).liftFin k)
    (Num.const _ 1) (Num.const _ 0)
  have test := e.iteEq (Num.const _ 1) le (Num.const _ 1)
  have all : Num Δ (fun z => bit (last (l z.1) z.2)) := by
    apply bit_forall (q := fun z j => (l z.1).get z.2 = (l z.1).get j → j.val ≤ z.2.val)
      (h.count.liftFin n)
    apply test.congr
    intro z
    simp only [bit_eq,(inj _).eq_iff]
    split
    · split
      · exact (bit_true fun _ => ‹_›).symm
      · exact (bit_false fun w => ‹¬ _› (w ‹_›)).symm
    · exact (bit_true fun w => False.elim (‹¬ _› w)).symm
  have r := Records.select (f := f) (v := fun i => (l i).get)
    (P := fun i => last (l i)) h.count h.entries all
  exact Word.congr r fun i => congrArg (records _) (keep_last _)

end GIE.Wire
