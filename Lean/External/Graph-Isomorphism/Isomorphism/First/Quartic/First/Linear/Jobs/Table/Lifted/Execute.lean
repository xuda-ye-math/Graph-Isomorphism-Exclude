module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Machine

@[expose] public section

/-!
# Executability of one traversal instruction

A failed search has an empty script. For a successful search the
imposed matrix is computed before entering the child, and all its
questions are covered by the port for this one instruction.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open GI.Vector.Homogeneous.Terminal
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled
open Abelian.Traversal (ticket tickets counters tickets_word ticket_size tickets_size)

variable {α : Type} {Γ : Context α} {z : α → Ground}

theorem trial_hit {v : ∀ i, Trial (z i)} {t : α → List Bits}
    (h : Parsed Γ (fun i => (v i).u))
    (hb : Num Γ (fun i => (v i).b.val)) (he : Num Γ (fun i => (v i).e.val))
    (hj : Num Γ (fun i => (v i).k.val))
    (port : Port Γ z (fun i => (v i).log))
    (ht : Word Γ (fun i => Stack.saved (t i)))
    (c : ∀ i, GeneratorCoset (z i).H) (hc : ∀ i, (v i).search = some (c i)) :
    Plays Γ (fun i => (v i).log.flatMap (z i).place.x.script)
      (fun i => Stack.advance (v i).move (t i)) := by
  let g := fun i => (c i).rep
  have rep := h.visible.rep (b := fun i => (v i).b) (e := fun i => (v i).e)
    (t := c) hb he hc
  have eq (i : α) : (v i).log = (z i).place.log ((v i).impose (g i)) := by
    rw [Trial.log,hc]
  have allow := port.restrict (fun i => (z i).place.used ((v i).impose (g i))) (by
    intro i q hq
    change q ∈ (v i).log
    rw [eq]
    exact hq)
  have run := h.visible.prepare (b := fun i => (v i).b) (u := g) (j := fun i => (v i).k)
    hb rep hj allow
  have next : Plays Γ (fun i => (z i).place.visible ((v i).impose (g i)))
      (fun i => Stack.advance (.tail ((v i).child (g i))) (t i)) := by
    apply run.finish
    intro β e hw
    exact Stack.begin_word ((h.reindex e).next
      (p := fun i => (v (e i)).u.child (v (e i)).b (g (e i)) (v (e i)).k) hw) (ht.reindex e)
  apply next.congr (fun i => congrArg (List.flatMap (z i).place.x.script) (eq i).symm)
  intro i
  rw [Trial.move,hc]

theorem run_trial : Runs trial := by
  apply run_rule
  intro α Γ z k v t port hw ht
  obtain ⟨hp,hj⟩ := readPair hw
  have h := parse (u := fun i => (v i).u) k hp
  obtain ⟨hb,he,hk⟩ := counters (j := fun i => (v i).s) hj
  have miss := h.visible.missed (b := fun i => (v i).b) (e := fun i => (v i).e) hb he
  apply Plays.cases miss
  · let f := @Subtype.val α (fun i => (v i).search = none)
    have out := Stack.resume_word (Word.const (Γ.reindex f) [false]) (ht.reindex f)
    apply (Plays.done out).congr
    · intro i
      rw [Trial.log,show (v (f i)).search = none from i.property]
      rfl
    · intro i
      rw [Trial.move,show (v (f i)).search = none from i.property]
  · let f := @Subtype.val α (fun i => (v i).search ≠ none)
    let c := fun i : {i // (v i).search ≠ none} =>
      (v (f i)).search.get (Option.isSome_iff_ne_none.mpr i.property)
    exact trial_hit (v := fun i => v (f i)) (t := t ∘ f)
      (h.reindex f) (hb.reindex f) (he.reindex f) (hk.reindex f)
      (port.reindex f) (ht.reindex f) c
      (fun i => (Option.some_get (Option.isSome_iff_ne_none.mpr i.property)).symm)

theorem executable : Runs machine := by
  unfold machine entry
  apply Runs.scan
  · apply Runs.choose
    · exact run_trial
    apply Runs.choose
    · exact run_low
    exact run_high
  exact run_complete

end GI.Quartic.TableRAM.Lifted.Cover.Traversal


