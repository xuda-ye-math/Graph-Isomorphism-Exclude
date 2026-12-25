module

public import Isomorphism.LogSquared.ProjectionRAM.ReadPlan

@[expose] public section

/-! # Replaying the chief series from the terminal entry to the original denominator -/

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
open GI.RAM.First.Quartic
namespace Site
variable (s : Step j)

variable {l : ∀ i, List (Site (q i))} {w : α → Bits}

theorem update (run : Runs s) (h : One.Reads Γ q) (words : Word Γ (fun i => frames line (l i)))
    (link : ∀ i a, value (l i) (w i) (a.val+1) = (s ((l i).get a)).answer) :
    Fold.Turn Γ (fun i => (l i).length) (fun i a => (s ((l i).get a)).log)
      (fun i => value (l i) (w i)) := by
  intro β Δ f inc a index old
  let u := fun i => (l (f i)).get (a i)
  have hx := h.pull inc
  have row := singleRow (q := q ∘ f) (l := fun i => l (f i))
    (words.pull f inc.1 inc.2) a index
  have pairs := old.congr fun i => before _ _ (a i)
  exact (run u ⟨hx,row,pairs⟩).congr (fun _ => rfl) (fun i => (link _ (a i)).symm)

theorem flatten (l : List (Site x)) :
    (List.finRange l.length).flatMap (fun i => (s (l.get i)).log) = l.flatMap fun u => (s u).log := by
  have e : (List.finRange l.length).map l.get = l := by rw [← List.ofFn_eq_map,List.ofFn_get]
  have z := congrArg (List.flatMap fun u => (s u).log) e
  rw [List.flatMap_map] at z
  exact z

theorem cap (l : List (Site x)) (w : Bits) (hw : w.length ≤ x.x.pairLimit) (i : ℕ) :
    (value l w i).length ≤ x.x.pairLimit := by
  unfold value
  split
  next hi => exact x.x.pair_limit _ (l.get ⟨i,hi⟩).short
  exact hw

theorem rewind (run : Runs s) (h : One.Reads Γ q) :
    Plays Γ (fun i => (transcript s (q i)).log)
      (fun i => (q i).x.pairs (record s (q i)).bottom.data) := by
  let b := fun i => record s (q i)
  let l := fun i => (b i).rows
  let w := fun i => (q i).x.pairs (b i).bottom.data
  obtain ⟨input,words⟩ := readPlan s h
  have hn := LabelCells.frames_num (w := fun i => line (x := q i)) (l := l) words
  have start := input.congr fun i => (b i).flow.start.symm
  have turn : Fold.Turn Γ (fun i => (l i).length) (fun i a => (s ((l i).get a)).log)
      (fun i => value (l i) (w i)) := update s (w := w) (l := l) run h words (fun i => (b i).flow.next)
  have k := Plays.fold (p := fun i a => (s ((l i).get a)).log)
    (u := fun i => value (l i) (w i)) start hn turn h.given.pairLimit
    (fun i a _ => cap _ _ ((q i).x.pair_limit _ (b i).short) a)
  exact k.congr (fun i => flatten s (l i)) (fun i => final (l i) (w i))

end Site

end GI.LogSquared.ProjectionRAM
end
