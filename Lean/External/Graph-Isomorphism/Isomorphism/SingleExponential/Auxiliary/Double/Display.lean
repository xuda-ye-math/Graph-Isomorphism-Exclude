module

public import Isomorphism.SingleExponential.Auxiliary.Double.Columns

@[expose] public section

/-!
# Writing the full request for a nonzero span

Only the positive-rank branch sends this packet. The faithful
permutations and their matrices use the identical compressed list.
The cost counter is capped directly by the letter-domain budget.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches RestoreRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

namespace Access

variable {α : Type} {Γ : Formula.Context α} {x : α → Job} (h : Access Γ x)
    (pos : ∀ i, 0 < (x i).pad.n)
include h

theorem square_generators :
    PermList Γ (fun i => ((x i).square (pos i)).listed.map (x i).numberedAction) := by
  apply Word.congr (h.letters.compressed h.degree)
  intro i
  exact congrArg (Codec.permutation (x i).degree).list.put
    (Window.compress_map (x i).numberedAction (x i).numbered_faithful
      ((x i).square (pos i)).read.D.correct groupMember_spec (x i).q.gens)

theorem square_lifts : Word Γ (fun i => ((x i).square (pos i)).lifts) := by
  let l := fun i => ((x i).square (pos i)).listed
  let n := fun i => (l i).length
  have a := h.square_generators pos
  have m := Atom.Probe.count (l := l) (f := fun i => (x i).numberedAction) a
  have t := Atom.Probe.entries (l := l) (f := fun i => (x i).numberedAction) a h.degree
  have w := (h.liftFin n).shiftedColumn (fun z => (l z.1).get z.2) t
  exact Double.series_word (f := fun i r => ((x i).square (pos i)).lift ((l i).get r)) m
    (w.congr fun z => ((x z.1).lifted (pos z.1) ((l z.1).get z.2)).symm)

theorem square_first : Word Γ (fun i => Double.series ((x i).square (pos i)).left) := by
  let m := fun i => (x i).q.m * 1
  have hm : Num Γ m := h.algebra.size.mul (Num.const _ 1)
  have w := (h.liftFin m).correctedColumn (fun z => z.2.cast (Nat.mul_one _)) (Num.finIndex Γ m)
  exact Double.series_word (f := fun i => ((x i).square (pos i)).left) hm
    (w.congr fun z => ((x z.1).first_column (pos z.1) z.2).symm)

theorem square_second : Word Γ (fun i => Double.series ((x i).square (pos i)).right) := by
  let m := fun i => (x i).side * 1
  have hm : Num Γ m := h.side.mul (Num.const _ 1)
  have w := Double.Padded.precomposed (p := fun z : Σ i, Fin (m i) => (x z.1).p)
    (n := fun z => (x z.1).q.n) (V := fun z => (x z.1).V) (fun z => (x z.1).q.b)
    (h.algebra.prime.liftFin m) (h.dimension.liftFin m)
    (fun z => z.2.cast (Nat.mul_one _)) (Num.finIndex Γ m)
  exact Double.series_word (f := fun i => ((x i).square (pos i)).right) hm
    (w.congr fun z => ((x z.1).second_column (pos z.1) z.2).symm)

theorem square_read : Double.Read Γ (fun i => (x i).square (pos i)) := by
  refine ⟨h.algebra.prime,Num.const _ 1,?_,?_,?_,?_,h.square_first pos,?_,h.square_second pos,
    h.square_generators pos,h.square_lifts pos⟩
  · exact (Word.const _ (Codec.nat.list.list.list.put [[[1]]])).congr
      fun i => (Double.Base.prime_table (p := (x i).p)).symm
  · have a := Double.Padded.projected (fun i => (x i).q.b) h.algebra.prime h.dimension
      (fun i => (x i).q.source) h.source
    exact a.congr fun i => ((x i).vector_eq (pos i) (x i).pad.source).symm
  · have a := Double.Padded.projected (fun i => (x i).q.b) h.algebra.prime h.dimension
      (fun i => (x i).q.target) h.target
    exact a.congr fun i => ((x i).vector_eq (pos i) (x i).pad.target).symm
  · exact h.algebra.table_word.congr fun i => (Double.Base.constants (x i).a).symm
  · have b := Double.Padded.constants (fun i => (x i).q.b) h.algebra.prime h.dimension
    exact b.congr fun i => (Double.Base.constants (rowEndBasis (x i).q.b)).symm

theorem square_display : Double.Display Γ (fun i => (x i).square (pos i)) := by
  obtain ⟨_,hb,le⟩ := h.budget
  exact ⟨h.degree,(Cap.capped hb h.degree).congr fun i => min_eq_right (le i),
    (h.square_read pos).payload⟩

end Access

end GI.RAM.Auxiliary.SingleExponential
