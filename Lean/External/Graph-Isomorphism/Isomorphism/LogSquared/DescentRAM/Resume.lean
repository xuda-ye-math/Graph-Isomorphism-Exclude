module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.LogSquared.DescentRAM.Local

@[expose] public section

/-!
# The two return instructions

The stack tag distinguishes upper and lower continuations. The success
bit of an upper reply distinguishes rejection from a further call.
Neither test inspects a proof field.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3300
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideTraversal
open GI.LogSquared.Wide

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Bound

variable {α β : Type} {Γ : Formula.Context α}

open GI.Faithful GI.RAM.First.Quartic.Inflation

variable {a : α → Root}

open Tape Labels

variable {l : α → Script} {v u : α → Bits}

namespace Fork

variable {t : ∀ i, Fork (a i)}

theorem answer_word (word : Word Γ (fun i => (t i).top)) :
    Word Γ (fun i => (t i).upper.output) := by
  have pairWord := (flag (tag := fun _ => false)
    (u := fun i => Labels.pair (t i).keep (t i).upper.output) word).2
  exact (readPair pairWord).2

theorem upper_reply (steps : ∀ i, (t i).Continues (v i))
    (word : Word Γ (fun i => (t i).top)) : Plays Γ (fun _ => []) v := by
  apply Plays.ifTest (leading (answer_word (t := t) word))
  · intro β f present
    have part (i : β) : ∃ h : (t (f i)).Hit,
        v (f i) = call h.lower.input ++ back h.carry := by
      rcases steps (f i) with ⟨none,_⟩ | yes
      · have bad := present i
        unfold Node.output at bad
        rw [none] at bad
        exact (Bool.false_ne_true bad).elim
      exact yes
    choose h eq using part
    exact Plays.done ((continued (t := fun i => t (f i)) (h := h) (word.reindex f)).congr
      fun i => (eq i).symm)
  · intro β f absent
    apply Plays.done
    apply (Word.const _ (back [false])).congr
    intro i
    rcases steps (f i) with ⟨_,eq⟩ | ⟨h,_⟩
    · exact eq.symm
    exact (absent i (by unfold Node.output; rw [h.hit]; rfl)).elim

end Fork

theorem resume_current (ok : ∀ i, (a i).ports.resume (u i) (l i) (v i))
    (word : Word Γ u) : Plays Γ l v := by
  apply Plays.ifTest (leading word)
  · intro β f tag
    have part (i : β) : ∃ (t : Fork (a (f i))) (h : t.Hit), u (f i) = h.bottom ∧
        v (f i) = back (Solvable.reply t.b.act h.shifted) := by
      rcases (ok (f i)).2 with ⟨t,eq,_⟩ | yes
      · exact (Bool.false_ne_true (show false = true from by
          have h := tag i; rw [eq] at h; exact h)).elim
      exact yes
    choose t h eq out using part
    have w := Fork.shifted (t := t) (h := h) ((word.reindex f).congr eq)
    exact (Plays.done w).congr (fun i => (ok (f i)).1.symm) (fun i => (out i).symm)
  · intro β f tag
    have part (i : β) : ∃ t : Fork (a (f i)), u (f i) = t.top ∧ t.Continues (v (f i)) := by
      rcases (ok (f i)).2 with yes | ⟨t,h,eq,_⟩
      · exact yes
      exact (tag i (by rw [eq]; rfl)).elim
    choose t eq steps using part
    have w := Fork.upper_reply (t := t) steps ((word.reindex f).congr eq)
    exact w.congr (fun i => (ok (f i)).1.symm) (fun _ => rfl)

theorem resume (Γ : Formula.Context α) (a : α → Root) :
    Tape.Executes Γ (fun i => (a i).ports.resume) := by
  intro β Δ e _ u l v
  exact resume_current (a := fun i => a (e i))

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideTraversal
end
