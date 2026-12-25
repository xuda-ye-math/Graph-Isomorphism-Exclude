module

public import GIMachine.Window.LogSquared.Channel
public import GIMachine.Window.LogSquared.Wrapper
public import Workspace.Lang.Lib.Perm

@[expose] public section

/-!
# Formulas building nested values with exact cell counts

Counts are computed alongside the values and are used in each list header.
All loop bounds come from the same caller context.
-/

namespace GI.RAM.Formula

open Machine.ValueEntry Cited

variable {α : Type} {Γ : Context α} {v : α → Val} {l : α → List Val} {n : α → ℕ}

structure Value (Γ : Context α) (v : α → Val) : Prop where
  size : Num Γ (fun a => (v a).cells.length)
  word : Word Γ (fun a => message (v a))

structure Values (Γ : Context α) (l : α → List Val) : Prop where
  count : Num Γ (fun a => (l a).length)
  size : Num Γ (fun a => (Val.cellsList (l a)).length)
  word : Word Γ (fun a => bits (Val.cellsList (l a)))

theorem Value.const (Γ : Context α) (v : Val) : Value Γ (fun _ => v) :=
  ⟨Num.const _ _,Word.const _ _⟩

theorem Num.value (h : Num Γ n) : Value Γ (fun a => .nat (n a)) := by
  refine ⟨(Num.const _ 2).congr (by intro; rfl),?_⟩
  apply ((Num.const Γ 0).put.append h.put).congr
  intro a; simp [message,bits,Codec.nat]

theorem Values.empty (Γ : Context α) : Values Γ (fun _ => []) :=
  ⟨Num.const _ 0,Num.const _ 0,Word.const _ []⟩

theorem Value.cons (h : Value Γ v) (t : Values Γ l) :
    Values Γ (fun a => v a :: l a) := by
  refine ⟨t.count.add (Num.const _ 1), (h.size.add t.size).congr ?_,
    (h.word.append t.word).congr ?_⟩
  · intro a; simp
  · intro a; simp [message,bits]

theorem Values.wrap (h : Values Γ l) : Value Γ (fun a => .list (l a)) := by
  refine ⟨((Num.const Γ 3).add h.size).congr ?_,
    ((Num.const Γ 1).put.append (h.count.put.append (h.size.put.append h.word))).congr ?_⟩
  · intro a; rw [Lang.cells_list,List.length_append]; rfl
  · intro a; simp [message,bits,Codec.nat]

theorem cell_count (t : List Val) :
    (Val.cellsList t).length = (t.map (fun v => v.cells.length)).sum := by
  induction t with
  | nil => rfl
  | cons v t ih => simp [ih]

theorem cell_concat (t : List Val) :
    bits (Val.cellsList t) = (t.map message).flatten := by
  induction t with
  | nil => rfl
  | cons v t ih =>
    rw [Lang.cellsList_cons,List.map_cons,List.flatten_cons,← ih]
    simp [bits,message]

theorem Values.tabulate (hn : Num Γ n) (f : ∀ a, Fin (n a) → Val)
    (h : Value (Γ.bindFin n) (fun z => f z.1 z.2)) :
    Values Γ (fun a => List.ofFn (f a)) := by
  refine ⟨hn.congr (fun _ => List.length_ofFn.symm),?_,?_⟩
  · apply (Num.sumFin hn (f := fun a i => (f a i).cells.length) h.size).congr
    intro a
    rw [cell_count,List.map_ofFn,Fin.sum_ofFn]
    rfl
  · apply (Word.tabulateFin hn (f := fun a i => message (f a i)) h.word).congr
    intro a
    rw [cell_concat,List.map_ofFn]
    rfl

theorem Value.function (hn : Num Γ n) {f : ∀ a, Fin (n a) → ℕ}
    (h : Num (Γ.bindFin n) (fun z => f z.1 z.2)) :
    Value Γ (fun a => Lang.encFun (f a)) := by
  simp only [Lang.encFun,← List.ofFn_eq_map]
  exact (Values.tabulate hn _ h.value).wrap

end GI.RAM.Formula
