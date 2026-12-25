module

public import Isomorphism.LogSquared.ProjectionRAM.Row

@[expose] public section

/-! # Paired registers between consecutive calls -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Layer
open GI.RAM.QuarticProjection
variable {q : α → One j}
open GI.Faithful.Inflated
open GI.RAM.First.Quartic.LabelStack (frames)
open GI.RAM.QuarticProjection.Inflation (row plan slice)
variable {x : One j}
namespace Site
variable (s : Step j) (l : List (Site x)) (w : Bits)

def value (i : ℕ) : Bits := if hi : i < l.length then (l.get ⟨i,hi⟩).input else w

theorem before (i : Fin l.length) : value l w i.val = (l.get i).input :=
  dite_eq_left i.isLt

theorem final : value l w l.length = w := dite_eq_right (lt_irrefl _)

theorem snoc (u : Site x) (i : ℕ) (hi : i ≤ l.length) :
    value (l ++ [u]) w i = value l u.input i := by
  rw [value,dite_eq_left (show i < (l ++ [u]).length by simp; omega),value]
  split
  next h => rw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_append_left h]
  next h =>
    have hi' : i = l.length := by omega
    subst i
    rw [List.get_eq_getElem,List.getElem_append_right le_rfl]
    simp

structure Flow (u v : Bits) : Prop where
  start : value l v 0 = u
  next : ∀ i : Fin l.length, value l v (i.val+1) = (s (l.get i)).answer

theorem empty : Flow s ([] : List (Site x)) w w :=
  ⟨rfl,fun i => Fin.elim0 i⟩

theorem Flow.push {l : List (Site x)} {w : Bits} (u : Site x)
    (h : Flow s l w u.input) : Flow s (l ++ [u]) w (s u).answer := by
  constructor
  · exact (snoc _ _ u 0 (Nat.zero_le _)).trans h.start
  rintro ⟨i,hi⟩
  have hle : i ≤ l.length := by simp at hi; omega
  dsimp only
  by_cases g : i < l.length
  · rw [snoc _ _ _ _ g,List.get_eq_getElem,List.getElem_append_left g]
    exact h.next ⟨i,g⟩
  · have hi' : i = l.length := by omega
    subst i
    rw [value,dite_eq_right (show ¬l.length + 1 < (l ++ [u]).length by simp),
      List.get_eq_getElem,List.getElem_append_right le_rfl]
    apply congrArg (fun v : Site x => (s v).answer)
    simp only [Nat.sub_self,List.getElem_cons_zero]

end Site

end GI.LogSquared.ProjectionRAM
end
