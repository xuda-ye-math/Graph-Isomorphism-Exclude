module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Ready

@[expose] public section

/-!
# Physical control of a batch of subproblems

Each live queue opens a suspended call. The return appends one
framed answer in order. An exhausted queue chooses its continuation
from the tag saved before the batch.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

variable {E F : Instructions}

theorem Ready.choose (h : Ready E) (g : Ready F) :
    Ready (fun p => LabelStack.branch (E p) (F p)) := by
  intro α Γ p k port x a l t step live hx ht
  have test : Num Γ (fun i => bit ((x i).headD false = true)) := by
    apply (hx.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
    intro i
    split
    · exact (bit_true ‹_›).symm
    exact (bit_false ‹_›).symm
  have tail := hx.drop (Num.const _ 1)
  apply Plays.cases test
  · let e := @Subtype.val α (fun i => (x i).headD false = true)
    apply h (Γ := Γ.reindex e) (p ∘ e) (k.weaken ⟨id,fun _ _ => rfl⟩) (port.reindex e)
      (fun i => (x (e i)).drop 1) (a ∘ e) (fun i => l (e i)) (t ∘ e) _
      (fun i => live (e i)) (tail.reindex e) (ht.reindex e)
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
    apply g (Γ := Γ.reindex e) (p ∘ e) (k.weaken ⟨id,fun _ _ => rfl⟩) (port.reindex e)
      (fun i => (x (e i)).drop 1) (a ∘ e) (fun i => l (e i)) (t ∘ e) _
      (fun i => live (e i)) (tail.reindex e) (ht.reindex e)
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

theorem Ready.finish (h : Ready F) : Ready (fun p => completed (F p)) := by
  intro α Γ p k port x a l t step live hx ht
  choose s v r eq good using step
  obtain ⟨hs,hv⟩ := readPair (hx.congr eq)
  exact h p k port _ a l t good live (writePair hs (readPair (readPair hv).2).1) ht

theorem queued {α : Type} {Γ : Context α} {s h a r : α → Bits}
    (hs : Word Γ s) (hh : Word Γ h) (ha : Word Γ a) (hr : Word Γ r) :
    Word Γ (fun i => queue (s i) (h i) (a i) (r i)) :=
  (Word.const _ [false,true]).append
    (GI.Graph.FirstPlans.Frame.Layers.Active.Run.Scan.flagged (Num.const _ 0) hr.length
      (writePair hs (writePair hh (writePair ha hr))))

theorem ready_waiting : Ready (fun _ => waiting) := by
  intro α Γ p _ _ x a l t step _ hx ht
  choose s v u y r eq ja jl using step
  rw [funext ja,funext jl]
  obtain ⟨hs,hw⟩ := readPair (hx.congr eq)
  obtain ⟨hv,hw⟩ := readPair hw
  obtain ⟨hu,hw⟩ := readPair hw
  obtain ⟨hy,hr⟩ := readPair hw
  exact Plays.done (Stack.push_word (writePair hs (writePair hv (writePair hu hr)))
    ((Word.const _ [false,false]).append (hv.append hy)) ht)

theorem ready_returning : Ready (fun _ => returning) := by
  intro α Γ p _ _ x a l t step _ hx ht
  choose s v u r z eq ja jl using step
  rw [funext ja,funext jl]
  have full := ((Word.bit _ true).append (hx.congr eq)).congr (fun _ => stash_bit ..)
  obtain ⟨hc,hz⟩ := readPair full
  obtain ⟨hs,hw⟩ := readPair hc
  obtain ⟨hv,hw⟩ := readPair hw
  obtain ⟨hu,hr⟩ := readPair hw
  exact Plays.done (Stack.begin_word (queued hs hv
    (hu.append (First.Listed.Pack.frame_word hz)) hr) ht)

theorem Ready.scan (h : Ready E) (g : Ready F) :
    Ready (fun p => scanner (E p) (F p)) :=
  by
    unfold scanner
    apply Ready.choose
    · exact @ready_returning
    apply Ready.choose
    · apply Ready.choose
      · exact @ready_waiting
      apply Ready.finish
      exact @g
    exact @h

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

