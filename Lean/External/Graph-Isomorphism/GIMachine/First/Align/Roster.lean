module

public import GIMachine.First.Align.Bundle
public import GIMachine.First.Restrict.Columns

@[expose] public section

/-!
# Numbering a source fiber

A scan retains every row whose parent is the requested label. The
resulting list is in the original order and gives both the width and
the zero-based lookup table for the child action.
-/

namespace GI.RAM.First.Align

open Formula

def selected (n : ℕ) (f : ℕ → ℕ) (v : ℕ) (i : Fin n) :=
  if f i.val = v then [i.val] else []

def points (n : ℕ) (f : ℕ → ℕ) (v : ℕ) :=
  (List.ofFn (selected n f v)).flatten

theorem points_filter (n : ℕ) (f : ℕ → ℕ) (v : ℕ) :
    points n f v =
      ((List.finRange n).filter (fun i => decide (f i.val = v))).map Fin.val := by
  suffices ∀ l : List (Fin n), (l.map (selected n f v)).flatten =
      (l.filter (fun i => decide (f i.val = v))).map Fin.val by
    rw [points,List.ofFn_eq_map]
    exact this _
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.flatten_cons,List.filter_cons,ih]
    by_cases h : f a.val = v <;> simp [selected,h]

variable {α : Type} {Γ : Context α} {n v : α → ℕ} {f : α → ℕ → ℕ}

theorem points_word (hn : Num Γ n) (hv : Num Γ v)
    (hf : Num (Γ.bindFin n) (fun z => f z.1 z.2.val)) :
    Word Γ (fun a => Codec.nat.list.put (points (n a) (f a) (v a))) := by
  let Δ := Γ.bindFin n
  let take := fun z : Σ a, Fin (n a) => selected (n z.1) (f z.1) (v z.1) z.2
  have size : Num Δ (fun z => (take z).length) := by
    apply (hf.iteEq (hv.liftFin n) (Num.const _ 1) (Num.const _ 0)).congr
    intro z
    unfold take selected
    split <;> rfl
  have bits : Word Δ (fun z => fields (take z)) := by
    apply (Word.iteEq hf (hv.liftFin n) (Num.finIndex Γ n).put (Word.const _ [])).congr
    intro z
    unfold take selected
    split
    · rw [fields_cons,fields_nil,List.append_nil]
    · rfl
  have len := Num.sumFin hn (f := fun a i => (take ⟨a,i⟩).length) size
  have vals := Word.tabulateFin hn (f := fun a i => fields (take ⟨a,i⟩)) bits
  apply (len.put.append vals).congr
  intro a
  change _ = Codec.nat.put (points (n a) (f a) (v a)).length ++ fields (points (n a) (f a) (v a))
  rw [points,List.length_flatten,List.map_ofFn,Fin.sum_ofFn,Restrict.flatten_fields,List.map_ofFn]
  rfl

namespace Bundle

def roster (z : Bundle) := points z.n (Parent.lookup z.data.wire) z.a.val

theorem roster_word {z : α → Bundle} (h : Word Γ (fun x => (z x).wire)) :
    Word Γ (fun a => Codec.nat.list.put (z a).roster) := by
  let rows := fun a => (z a).n
  have hn : Num Γ rows := Restrict.rows_num (table_word h)
  exact points_word (f := fun a => Parent.lookup (z a).data.wire) hn (a_num h)
    (Parent.lookup_num ((data_word h).liftFin rows) (Num.finIndex Γ rows))

end Bundle

end GI.RAM.First.Align
