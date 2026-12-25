module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Pieces

@[expose] public section

/-!
# The first balanced pair of masks

The test on each side compares its size to the degree and checks that
no narrow piece straddles it. The enumeration contains every ordered
pair, including repetitions. Disjointness is a separate final test.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential
open First.Quartic.LabelScheme First.Affine.Chart.Letters TreeWire
open scoped Classical

def pairCode (q : Instance) (p : Finset q.X × Finset q.X) :=
  Replay.wrap ((board q).code p.1) ++ (board q).code p.2

variable {α : Type} {Γ : Context α} {q : α → Instance}

theorem readPair (q : α → Instance) (p : ∀ i, Finset (q i).X × Finset (q i).X)
    (hp : Word Γ (fun i => pairCode (q i) (p i))) :
    Cover.Shown Γ (fun i => board (q i)) (fun i => (p i).1) ∧
      Cover.Shown Γ (fun i => board (q i)) (fun i => (p i).2) :=
  ⟨(Replay.leading hp).congr (fun _ => Replay.part_wrap _ _),
    (Replay.suffix hp).congr (fun _ => Replay.rest_wrap _ _)⟩

namespace Input

variable {x : ∀ i, Frame Forest.history (q i)} (v : Input Γ x)
    (P : ∀ i, Forest.Pieces (Forest.group (x i)))
    (h : Family Γ q (fun i => (P i).sets))
include v

theorem pairs : Archive.Visible Γ (fun i => pairCode (q i))
    (fun i => Forest.allMasks (q i) ×ˢ Forest.allMasks (q i)) := by
  let l := fun i => Forest.allMasks (q i)
  let n := fun i => (l i).length
  let m := fun z : Σ i, Fin (n i) => n z.1
  have c := Archive.Visible.count v.masks
  have a := (Archive.Visible.entries v.masks).liftFin m
  have b := Archive.Visible.entries (Archive.Visible.liftFin v.masks n)
  have h := Archive.product (f := fun i => pairCode (q i)) l l (fun _ => id) c c
    ((Replay.wrapping a).append b)
  exact Archive.Visible.congr h (fun _ => List.map_id _)

include h

theorem good (a : ∀ i, Finset (q i).X) (ha : Cover.Shown Γ (fun i => board (q i)) a) :
    Num Γ (fun i => bit (Forest.Output.Good (P i) (a i))) := by
  let l := fun i => Forest.Order.list (q i) (P i).sets
  let n := fun i => (l i).length
  let b := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  let c := fun z : Σ i, Fin (n i) => a z.1
  let y := fun z : Σ i, Fin (n i) => q z.1
  have hb := Archive.Visible.entries h
  have hc := ha.liftFin n
  have t := either (subset y b c hb hc) (disjoint y b c hb hc)
  have f := every (l := l) (p := fun i d => d ⊆ a i ∨ Disjoint d (a i))
    (Archive.Visible.count h) t
  have m := Cover.Shown.card ha
  have lo := ForestRAM.le v.degree ((Num.const _ 4).mul m)
  have hi := ForestRAM.le ((Num.const _ 3).mul m) v.degree
  apply (bit_and f (bit_and lo hi)).congr
  intro i
  simp only [l,Forest.Order.mem,Forest.Output.Good,Forest.Pieces.Whole]

theorem candidates : Archive.Visible Γ (fun i => pairCode (q i))
    (fun i => Forest.Output.candidates (P i)) := by
  let l := fun i => Forest.allMasks (q i) ×ˢ Forest.allMasks (q i)
  let n := fun i => (l i).length
  let y := fun z : Σ i, Fin (n i) => q z.1
  let p := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  obtain ⟨a,b⟩ := readPair y p (Archive.Visible.entries v.pairs)
  have w := v.liftFin n
  have hh := Archive.Visible.liftFin h n
  have d := w.good (fun z => P z.1) hh _ a
  have e := w.good (fun z => P z.1) hh _ b
  have t := bit_and d (bit_and e (disjoint y _ _ a b))
  exact Archive.Visible.filter v.pairs (fun i z => decide (Forest.Output.Fits (P i) z))
    (t.congr fun _ => by rw [decide_eq_true_eq]; rfl)

theorem pair :
    Cover.Shown Γ (fun i => board (q i)) (fun i => (Forest.Output.pair (P i)).1) ∧
    Cover.Shown Γ (fun i => board (q i)) (fun i => (Forest.Output.pair (P i)).2) :=
  readPair q _ (head (v.candidates P h) (fun i => Forest.Output.nonempty (P i)))

end Input
end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM
