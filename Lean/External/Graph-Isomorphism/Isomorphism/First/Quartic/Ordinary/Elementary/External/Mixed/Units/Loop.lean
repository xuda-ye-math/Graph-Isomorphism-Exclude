module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Transition

@[expose] public section

/-!
# Bounded iteration and the final idempotent test

The two saved rows have a fixed number of coordinates and are
bounded by the unary prime. The machine runs for the number of
given generators, then tests both remainders for zero.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.RAM.Quartic.Aligned.Common

open GI.FiniteAlgebra.Cut (rem inversePiece firstCut loop finish decideConjugacy)

namespace Ready

variable {α : Type} {Γ : Formula.Context α} {s : α → Stage}
    (h : Ready Γ s)
include h

variable (e f : ∀ i, (s i).B)
    (he : Word Γ (fun i => (s i).row (e i))) (hf : Word Γ (fun i => (s i).row (f i)))
include he hf

theorem iterate :
    Word Γ (fun i => (s i).pack (finish (s i).c (e i) (f i))) := by
  let z := fun i k => loop (s i).c (e i) (f i) k 0 0
  let v := fun i k => (s i).pack (z i k)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun t => v t.1 t.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have init : Word Γ (fun i => v i 0) := (Fields.frame_word h.zero).append h.zero
  have cur : Word Δ (fun t => v t.1 t.2) := Word.input Δ none
  have step := (h.weaken inc).move (fun t => e t.1) (fun t => f t.1)
    (fun t => z t.1 t.2) (he.weaken inc) (hf.weaken inc) cur
  exact Word.iterate (v := v) init h.count
    (step.congr (fun t => congrArg (s t.1).pack ((s t.1).advance (e t.1) (f t.1) t.2 0 0).symm))
    h.capacity (fun i k _ => (s i).small (z i k))

theorem decide :
    Word Γ (fun i => (s i).answer (decideConjugacy (s i).c (e i) (f i))) := by
  let c := fun i => (s i).c
  let x := fun i => (finish (c i) (e i) (f i)).1
  let y := fun i => (finish (c i) (e i) (f i)).2
  obtain ⟨hx,hy⟩ := Fields.split (h.iterate e f he hf)
  have l := Nonunit.is_zero c _ (h.rest e x y he hx hy)
  have r := Nonunit.is_zero c _ (h.rest f y x hf hy hx)
  apply cases_word (bit_and l r)
  · apply ((Word.bit Γ true).append (h.add x y hx hy) |>.reindex Subtype.val).congr
    intro i
    rw [decideConjugacy,ite_eq_left i.property]
    rfl
  · apply (Word.bit _ false).congr
    intro i
    rw [decideConjugacy,ite_eq_right i.property]
    rfl

end Ready

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM
