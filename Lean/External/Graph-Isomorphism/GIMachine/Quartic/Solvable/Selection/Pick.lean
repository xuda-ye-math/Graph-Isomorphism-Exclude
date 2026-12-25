module

public import GIMachine.Quartic.Solvable.Selection.Lists

@[expose] public section

/-!
# First successful entry in a bounded list

Frame each successful payload and append a framed default. The first
frame then yields the requested answer even when there are no matches.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Selection

open Formula Image GI.FiniteAlgebra
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {F : α → Frame}

open First.Labels

private theorem first_frame {A : Type} (xs : List A) (p : A → Bool) (v : A → Bits) (d : Bits) :
    ∃ t, (xs.flatMap fun x => if p x then frame (v x) else []) ++ frame d =
      pair (((xs.find? p).map v).getD d) t := by
  induction xs with
  | nil => exact ⟨[],(List.append_nil _).symm⟩
  | cons x xs ih =>
    rw [List.flatMap_cons,List.find?_cons]
    cases he : p x with
    | false => exact ih
    | true => exact ⟨_,List.append_assoc _ _ _⟩

theorem pick {A : α → Type} (xs : ∀ i, List (A i)) (p : ∀ i, A i → Bool)
    (v : ∀ i, A i → Bits) {d : α → Bits}
    (hx : Num Γ (fun i => (xs i).length))
    (hp : Num (Γ.bindFin fun i => (xs i).length)
      (fun z => bit (p z.1 ((xs z.1).get z.2) = true)))
    (hv : Word (Γ.bindFin fun i => (xs i).length)
      (fun z => v z.1 ((xs z.1).get z.2))) (hd : Word Γ d) :
    Word Γ (fun i => (((xs i).find? (p i)).map (v i)).getD (d i)) := by
  let save := fun i x => if p i x then frame (v i x) else []
  have h : Word Γ (fun i => (xs i).flatMap (save i)) := by
    apply Restrict.flatMap_word (l := xs) (f := save) hx
    apply (Word.iteEq hp (Num.const _ 1) (hv.length.put.append hv) (Word.const _ [])).congr
    intro z
    simp only [save,bit_eq,frame]
  choose t ht using fun i => first_frame (xs i) (p i) (v i) (d i)
  exact (readPair ((h.append (hd.length.put.append hd)).congr ht)).1

theorem all {A : α → Type} (xs : ∀ i, List (A i)) (p : ∀ i, A i → Bool)
    (hx : Num Γ (fun i => (xs i).length))
    (hp : Num (Γ.bindFin fun i => (xs i).length)
      (fun z => bit (p z.1 ((xs z.1).get z.2) = true))) :
    Num Γ (fun i => bit ((xs i).all (p i) = true)) := by
  apply (bit_forall (q := fun i j => p i ((xs i).get j) = true) hx hp).congr
  intro i
  rw [List.all_eq_true]
  apply congrArg bit
  exact propext ⟨fun h x hx => by obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx; exact h j,
    fun h j => h _ (List.get_mem _ j)⟩

theorem test_not {b : α → Bool} (h : Num Γ (fun i => bit (b i = true))) :
    Num Γ (fun i => bit ((!b i) = true)) := by
  apply (bit_not h).congr
  intro i
  simp

theorem test_and {b c : α → Bool} (h : Num Γ (fun i => bit (b i = true)))
    (k : Num Γ (fun i => bit (c i = true))) : Num Γ (fun i => bit ((b i && c i) = true)) := by
  apply (bit_and h k).congr
  intro i
  simp

theorem test_or {b c : α → Bool} (h : Num Γ (fun i => bit (b i = true)))
    (k : Num Γ (fun i => bit (c i = true))) : Num Γ (fun i => bit ((b i || c i) = true)) := by
  apply (bit_not (bit_and (bit_not h) (bit_not k))).congr
  intro i
  cases hb : b i <;> simp

end GI.RAM.First.Quartic.Inflation.Solvable.Selection
