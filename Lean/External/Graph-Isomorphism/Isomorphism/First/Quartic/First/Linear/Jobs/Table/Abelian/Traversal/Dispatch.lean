module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Traversal.Rules

@[expose] public section

/-!
# Dispatching batched row commands

A completed queue uses its final continuation. Otherwise it
launches the next child under the common header. All controller
moves other than the row and trial rules have empty request lists.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled

variable {r : Rates} {a : ℕ}

open Labelled.Interpreter (queued)

variable {E F : Machine r a}

theorem Runs.choose (h : Runs E) (g : Runs F) :
    Runs (fun p => branch (E p) (F p)) := by
  intro α Γ p k x a l t step port hx ht
  have test : Num Γ (fun i => bit ((x i).headD false = true)) := by
    apply (hx.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
    intro i
    split
    · exact (bit_true ‹_›).symm
    exact (bit_false ‹_›).symm
  have tail := hx.drop (Num.const _ 1)
  apply Plays.cases test
  · let e := @Subtype.val α (fun i => (x i).headD false = true)
    apply h (Γ := Γ.reindex e) (p ∘ e) (k.weaken ⟨id,fun _ _ => rfl⟩)
      (fun i => (x (e i)).drop 1) (a ∘ e) (fun i => l (e i)) (t ∘ e) _
      (port.reindex e) (tail.reindex e) (ht.reindex e)
    intro i
    have v := step (e i)
    have eq : (x (e i)).headD false = true := i.property
    cases he : x (e i) with
    | nil => rw [he] at eq; contradiction
    | cons b u =>
      rw [he] at v eq
      cases b
      · contradiction
      exact v
  · let e := @Subtype.val α (fun i => ¬(x i).headD false = true)
    apply g (Γ := Γ.reindex e) (p ∘ e) (k.weaken ⟨id,fun _ _ => rfl⟩)
      (fun i => (x (e i)).drop 1) (a ∘ e) (fun i => l (e i)) (t ∘ e) _
      (port.reindex e) (tail.reindex e) (ht.reindex e)
    intro i
    have v := step (e i)
    have eq : ¬(x (e i)).headD false = true := i.property
    cases he : x (e i) with
    | nil => rw [he] at v; exact False.elim v
    | cons b u =>
      rw [he] at v eq
      cases b
      · exact v
      exact False.elim (eq rfl)

theorem Runs.finish (h : Runs F) : Runs (fun p => completed (F p)) := by
  intro α Γ p k x a l t step port hx ht
  choose s v r eq good using step
  obtain ⟨hs,hv⟩ := readPair (hx.congr eq)
  exact h p k _ a l t good port (writePair hs (readPair (readPair hv).2).1) ht

theorem ready_waiting : Runs (r := r) (a := a) (fun _ => waiting) := by
  intro α Γ p _ x a l t step _ hx ht
  choose s v u y r eq ja jl using step
  rw [funext ja,funext jl]
  obtain ⟨hs,hw⟩ := readPair (hx.congr eq)
  obtain ⟨hv,hw⟩ := readPair hw
  obtain ⟨hu,hw⟩ := readPair hw
  obtain ⟨hy,hr⟩ := readPair hw
  exact Plays.done (Stack.push_word (writePair hs (writePair hv (writePair hu hr)))
    ((Word.const _ [false,false]).append (hv.append hy)) ht)

theorem ready_returning : Runs (r := r) (a := a) (fun _ => returning) := by
  intro α Γ p _ x a l t step _ hx ht
  choose s v u r z eq ja jl using step
  rw [funext ja,funext jl]
  have full := ((Word.bit _ true).append (hx.congr eq)).congr (fun _ => stash_bit ..)
  obtain ⟨hc,hz⟩ := readPair full
  obtain ⟨hs,hw⟩ := readPair hc
  obtain ⟨hv,hw⟩ := readPair hw
  obtain ⟨hu,hr⟩ := readPair hw
  exact Plays.done (Stack.begin_word (queued hs hv
    (hu.append (First.Listed.Pack.frame_word hz)) hr) ht)

theorem Runs.scan (h : Runs E) (g : Runs F) :
    Runs (fun p => scanner (E p) (F p)) :=
  by
    unfold scanner
    apply Runs.choose
    · exact @ready_returning r a
    apply Runs.choose
    · apply Runs.choose
      · exact @ready_waiting r a
      apply Runs.finish
      exact @g
    exact @h


end GI.Quartic.TableRAM.Primitive.Abelian.Traversal

