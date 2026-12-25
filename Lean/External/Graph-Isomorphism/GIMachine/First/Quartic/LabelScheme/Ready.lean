module

public import GIMachine.First.Quartic.LabelScheme.Correct
public import GIMachine.First.Quartic.LabelScheme.Dispatch

@[expose] public section

/-!
# Testing the cases of the semantic branch function

Only three values are inspected before a split. They are the active
cardinality, the fixed flag, and the occupied cardinality. Terminal
nodes are recognized from the first test alone.
-/

namespace GI.RAM.First.Quartic.LabelScheme.Job

open GI.Tables GI.Tables.Label Formula Image GI.RAM.First.Quartic.LabelScheme.Tree

variable {α : Type} {Γ : Context α} {e : α → Job} {t : α → Bits}

private theorem regular (h : Visible Γ (fun i => (e i).part)) (ht : Word Γ t)
    (ha : ∀ i, ¬(e i).part.A.card = 1) (hf : ∀ i, ¬(e i).fixed = true) :
    Word Γ (fun i => dispatch system (e i) (t i) (branch (e i))) := by
  have many (i : α) : 2 ≤ (e i).part.A.card := by
    have := (e i).part.ha
    have := ha i
    omega
  apply cases_word h.localTest
  · let u := @Subtype.val α (fun i => (e i).part.occupied.card ≤ 1)
    apply ((h.reindex u).localDispatch (fun j => j.property) (fun j => many j.val)
      (ht.reindex u) (e ∘ u)).congr
    intro j
    dsimp only [Function.comp_apply,u,branch]
    rw [dite_eq_right (ha _),dite_eq_right (hf _),dite_eq_left j.property]
  · let u := @Subtype.val α (fun i => ¬(e i).part.occupied.card ≤ 1)
    apply ((h.reindex u).clusterDispatch (fun j => Nat.lt_of_not_ge j.property)
      (ht.reindex u) (e ∘ u)).congr
    intro j
    dsimp only [Function.comp_apply,u,branch]
    rw [dite_eq_right (ha _),dite_eq_right (hf _),dite_eq_right j.property]

private theorem multiple (h : Visible Γ (fun i => (e i).part)) (ht : Word Γ t)
    (ha : ∀ i, ¬(e i).part.A.card = 1) (flag : Num Γ (fun i => bit ((e i).fixed = true))) :
    Word Γ (fun i => dispatch system (e i) (t i) (branch (e i))) := by
  apply cases_word flag
  · let u := @Subtype.val α (fun i => (e i).fixed = true)
    have hm (j : {i // (e i).fixed = true}) := (e j.val).lock j.property
    have many (i : α) : 2 ≤ (e i).part.A.card := by
      have := (e i).part.ha
      have := ha i
      omega
    apply ((h.reindex u).fixedDispatch hm (fun j => many j.val) (ht.reindex u)
      (Word.const _ []) (e ∘ u)).congr
    intro j
    dsimp only [Function.comp_apply,u,branch]
    rw [dite_eq_right (ha _),dite_eq_left j.property]
  · let u := @Subtype.val α (fun i => ¬(e i).fixed = true)
    exact regular (e := e ∘ u) (h.reindex u) (ht.reindex u) (fun j => ha j.val)
      (fun j => j.property)

theorem ready : Ready system := by
  intro α Γ e t hk ht
  obtain ⟨h,flag⟩ := Visible.read (x := fun i => (e i).part) (b := fun i => (e i).fixed) hk
  apply cases_word (bit_eq_num h.active.card (Num.const _ 1))
  · let u := @Subtype.val α (fun i => (e i).part.A.card = 1)
    have x := (h.active.reindex u).single (fun j => j.property)
    apply (back_word ((Num.const _ 0).put.append x.put) (ht.reindex u)).congr
    intro j
    dsimp only [Function.comp_apply,u,system,branch]
    rw [dite_eq_left j.property,dispatch]
    change _ = back (e j.val).answer _
    rw [single _ j.property]
    rfl
  · let u := @Subtype.val α (fun i => ¬(e i).part.A.card = 1)
    exact multiple (e := e ∘ u) (h.reindex u) (ht.reindex u)
      (fun j => j.property) (flag.reindex u)

end GI.RAM.First.Quartic.LabelScheme.Job
