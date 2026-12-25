module

public import Isomorphism.LogSquared.FrameRAM.SweepSpace

@[expose] public section

/-! # Execute all displayed batches with one bounded coset register -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open Support
variable {l : ∀ i, List (a i).v.P.I} {k : α → ℕ} (span : SpanRead Γ a l k)
    (c : ∀ i j, (a i).Screen ((a i).batch (l i) (k i) j))

include span in
theorem Entry.sweepWord (h : Entry Γ a l)
    (op : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (words (l (e i)).length (k (e i))).length, Num Δ (fun i => (j i).val) →
      Mask Δ (a ∘ e) (fun i => l (e i)) (fun i => (a (e i)).batch (l (e i)) (k (e i)) (j i)) →
      ∀ r : ∀ i, (a (e i)).Answer, Word Δ (fun i => (a (e i)).output (r i)) →
      (∀ i, (a (e i)).solutions ⊆ answers (r i)) →
      Word Δ (fun i => (a (e i)).output ((c (e i) (j i)).advance (r i)))) :
    Word Γ (fun i => (a i).output (swept (c i))) := by
  let m := fun i => (words (l i).length (k i)).length
  let w := fun i n => (a i).output (sweep (c i) n)
  have count := Atom.Probe.count (l := fun i => (a i).seeds) (f := fun i => ⇑(a i).act) h.seeds
  have bound := capacity_num h.degree (count.add (h.degree.mul h.degree))
  have one : Scan.Table Γ (fun i => (a i).act 1) :=
    Word.congr (Scan.Table.identity h.degree) fun i =>
      congrArg (Codec.permutation _).put (map_one (a i).act).symm
  have init : Word Γ (fun i => w i 0) :=
    (Word.bit _ true).append (Word.append h.seeds one)
  refine Word.iterateFin (v := w) init span.rows ?_ bound
    (fun i n _ => fits _ _ _ (sweep_space _ n))
  let Δ := (Γ.bindFin m).adjoin (fun z => w z.1 z.2.val)
  have inc : Inclusion Γ Δ Sigma.fst := ⟨fun i => some (some i),fun _ _ => rfl⟩
  have hj : Num Δ (fun z => z.2.val) := (Num.finIndex Γ m).pull id some (fun _ _ => rfl)
  apply (op inc Sigma.snd hj ((h.pull inc).batchMask (span.pull inc) Sigma.snd hj) (fun z => sweep (c z.1) z.2.val)
    (Word.input Δ none) (fun z => sweep_keeps _ _)).congr
  intro z
  exact congrArg (a z.1).output (sweep_next _ z.2).symm

end Node

end GI.LogSquared.FrameRAM
end
