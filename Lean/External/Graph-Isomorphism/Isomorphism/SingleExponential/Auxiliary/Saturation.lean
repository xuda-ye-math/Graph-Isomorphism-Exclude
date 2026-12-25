module

public import Isomorphism.SingleExponential.Auxiliary.Operators
public import Isomorphism.SingleExponential.Auxiliary.Jobs
public import GIReduce.Vector.SingleExponential.Algebra
public import GIMachine.Quartic.Affine.Operators.Saturate
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Child.Terms

@[expose] public section

/-!
# Bounded saturation of the row coefficient algebra

Compute each left multiple in the fixed endomorphism coordinates,
then echelon-reduce at the end of the round. The iteration bound is
the number of coordinates. The number of rows retained after each
positive round is at most the same bound.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches GI.Position.Batches.Mixed Prime Cut
open GI.RAM.Quartic GI.FiniteAlgebra Module Elimination

namespace View

variable {α : Type} {Γ : Formula.Context α} {b : α → Batch} (h : View Γ b)

include h

theorem columns : Num Γ (fun i => (b i).cols.tests.length) :=
  Nonunit.basis_width (fun i => (b i).slotBasis) (h.k.mul h.k)

variable (xs ys : ∀ i, List (RowEnd (ZMod (b i).x.B.p) (b i).U))
    (hx : Word Γ (fun i => rows (b i).cols.tests (xs i)))
    (hy : Word Γ (fun i => rows (b i).cols.tests (ys i)))

include hx hy in
theorem extend :
    Word Γ (fun i => rows (b i).cols.tests
      (extendRows ((xs i).map (LinearMap.mulLeft (ZMod (b i).x.B.p))) (ys i))) := by
  let l := fun i => (xs i).length
  let m := fun z : Σ i, Fin (l i) => (ys z.1).length
  let x := fun z : Σ i, Fin (l i) => (xs z.1).get z.2
  let y := fun z : Σ v, Fin (m v) => (ys z.1.1).get z.2
  have left := (all_rows h.columns hx).liftFin m
  have right := all_rows (Γ := Γ.bindFin l) (p := fun z => (b z.1).x.B.p)
    (V := fun z => RowEnd (ZMod (b z.1).x.B.p) (b z.1).U)
    (cs := fun z => (b z.1).cols.tests) (xs := fun z => ys z.1)
    (h.columns.liftFin l) (hy.liftFin l)
  have prod := ((h.liftFin l).liftFin m).multiply (fun z => x z.1) y left right
  let f := fun i (u v : RowEnd (ZMod (b i).x.B.p) (b i).U) => (b i).endRow (u*v)
  have body := First.Restrict.flatMap_word (Γ := Γ.bindFin l) (l := fun z => ys z.1)
    (f := fun z => f z.1 (x z)) ((count hy).liftFin l) prod
  have all := First.Restrict.flatMap_word (l := xs)
    (f := fun i u => (ys i).flatMap (f i u)) (count hx) body
  have data : Word Γ (fun i => rows (b i).cols.tests
      ((xs i ×ˢ ys i).map fun p => p.1*p.2)) :=
    (((count hx).mul (count hy)).put.append all).congr fun _ => (Operators.cross_eq ..).symm
  exact (append_rows hy data).congr fun i =>
    congrArg (rows (b i).cols.tests) (Operators.extend_eq ..).symm

set_option maxHeartbeats 550000 in
include hx in
theorem saturate :
    Word Γ (fun i => rows (b i).cols.tests
      (FiniteAlgebra.saturate (b i).cols.tests ((xs i).map (LinearMap.mulLeft (ZMod (b i).x.B.p)))
        [1] (b i).cols.tests.length)) := by
  let cs := fun i => (b i).cols.tests
  let n := fun i => (cs i).length
  let ops := fun i => (xs i).map (LinearMap.mulLeft (ZMod (b i).x.B.p))
  let l := fun i => FiniteAlgebra.saturate (cs i) (ops i) [1]
  let v := fun i j => rows (cs i) (l i j)
  let Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)
  have start : Word Γ (fun i => v i 0) := Elimination.singleton h.one
  have next : Word Δ (fun z => v z.1 (z.2.val+1)) := by
    have H := (h.liftFin n).pull id (Δ := Δ) some (fun _ _ => rfl)
    have hx' : Word Δ (fun z => rows (cs z.1) (xs z.1)) :=
      (hx.liftFin n).pull id some (fun _ _ => rfl)
    let ys := fun z : Σ i, Fin (n i) => l z.1 z.2.val
    have he := H.extend (fun z => xs z.1) ys hx' (Word.input Δ none)
    have out := Elimination.echelon (Γ := Δ) (p := fun z => (b z.1).x.B.p)
      (V := fun z => RowEnd (ZMod (b z.1).x.B.p) (b z.1).U)
      (fun z => cs z.1) (fun z => extendRows (ops z.1) (ys z))
      H.visible.seen.prime H.columns he
    apply out.congr
    intro z
    dsimp only [v,ys,l]
    rw [FiniteAlgebra.saturate]
  exact Word.iterateFin (v := v) start h.columns next
    (capacity_num h.visible.seen.prime (h.columns.add (Num.const _ 1)) h.columns)
    (fun _ _ _ => Operators.saturate_bound ..)

end View

end GI.RAM.Auxiliary.SingleExponential.Mixed
