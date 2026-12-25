module

public import GIMachine.First.Wreath.Right

@[expose] public section

/-!
# Values in a positive cell and inverse images

The zeros used by subtraction in these formulas are ordinary positions.
The input tag is always tested before a possibly absent cell is used.
-/

namespace GI.RAM.First.Blocks

open GI.Tables GI.Faithful Formula

def inverse (s : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  ∑ j ∈ Finset.range s, if f j = i then j else 0

def length (w : Bits) := field w.tail 0
def value (s : ℕ) (w : Bits) (k j : ℕ) := Meet.image (s+1) w.tail k j - 1
def representative (s : ℕ) (w : Bits) := value s w (length w)

variable {G : Type} [Group G] {s d : ℕ}

theorem inverse_eq (p : Perm s) (f : ℕ → ℕ)
    (hf : ∀ j : Fin s, f j.val = (p j).val) (i : Fin s) :
    inverse s f i.val = (p⁻¹ i).val := by
  rw [inverse,Finset.sum_eq_single_of_mem (p⁻¹ i).val (Finset.mem_range.mpr (p⁻¹ i).isLt)]
  · rw [hf,show p (p⁻¹ i) = i from p.apply_symm_apply _,ite_eq_left rfl]
  · intro k hk hne
    apply ite_eq_right
    intro h
    let j : Fin s := ⟨k,Finset.mem_range.mp hk⟩
    have e : p j = i := Fin.ext ((hf j).symm.trans h)
    exact hne (congrArg Fin.val (p.injective (e.trans (p.apply_symm_apply i).symm)))

theorem length_eq (R : Numbered d s G) (a : GeneratorCoset G) :
    length (Meet.tag (some (a.project R.action))) = a.generators.length := by
  have e := Meet.rows_count (a.project R.action) []
  rw [List.append_nil] at e
  exact e.trans (List.length_map _)

theorem value_eq (R : Numbered d s G) (a : GeneratorCoset G)
    (k : Fin a.generators.length) (j : Fin s) :
    value s (Meet.tag (some (a.project R.action))) k.val j.val =
      (R.action (a.generators.get k) j).val := by
  have hk : k.val < (Meet.rows (a.project R.action)).length := by
    simp only [Meet.rows_length,GeneratorCoset.project,List.length_map]
    exact k.isLt.trans (Nat.lt_succ_self _)
  have e := Meet.rows_image (a.project R.action) [] ⟨k.val,hk⟩ j
  have h : k.val < (a.generators.map R.action).length := by simp
  simp only [List.append_nil,Meet.rows,GeneratorCoset.project,List.get_eq_getElem,
    List.getElem_append_left h,List.getElem_map] at e
  exact (congrArg (fun x => x-1) e).trans (Nat.add_sub_cancel _ 1)

theorem representative_eq (R : Numbered d s G) (a : GeneratorCoset G) (j : Fin s) :
    representative s (Meet.tag (some (a.project R.action))) j.val = (R.action a.rep j).val := by
  rw [representative,length_eq]
  have hk : a.generators.length < (Meet.rows (a.project R.action)).length := by
    simp [GeneratorCoset.project,Meet.rows_length]
  have e := Meet.rows_image (a.project R.action) [] ⟨a.generators.length,hk⟩ j
  have h : (a.generators.map R.action).length ≤ a.generators.length := by simp
  simp only [List.append_nil,Meet.rows,GeneratorCoset.project,List.get_eq_getElem,
    List.getElem_append_right h,List.length_map,Nat.sub_self,List.getElem_cons_zero] at e
  exact (congrArg (fun x => x-1) e).trans (Nat.add_sub_cancel _ 1)

variable {α : Type} {Γ : Context α} {s i j : α → ℕ} {w : α → Bits}

theorem inverse_num {f : α → ℕ → ℕ} (hs : Num Γ s)
    (hf : Num Γ.bind (fun z => f z.1 z.2)) (hi : Num Γ i) :
    Num Γ (fun x => inverse (s x) (f x) (i x)) :=
  Num.sum' hs (Num.iteEq hf hi.lift (Num.index Γ) (Num.const _ 0))

theorem length_num (hw : Word Γ w) : Num Γ (fun x => length (w x)) :=
  (tail_word hw).headField

theorem value_num (hs : Num Γ s) (hw : Word Γ w) (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun x => value (s x) (w x) (i x) (j x)) :=
  (Meet.image_num (hs.add (Num.const _ 1)) (tail_word hw) hi hj).sub (Num.const _ 1)

theorem representative_num (hs : Num Γ s) (hw : Word Γ w) (hj : Num Γ j) :
    Num Γ (fun x => representative (s x) (w x) (j x)) :=
  value_num hs hw (length_num hw) hj

end GI.RAM.First.Blocks
