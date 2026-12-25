module

public import GIReduce.Bound.LogSquared.Central.Terminal
public import GIReduce.Bound.LogSquared.Central.Degree

@[expose] public section

/-!
# A projective request at an actual endpoint

Only the image of the transporter is needed. Equality in this image
is sufficient because its kernel fixes every annihilator. The table
of answers can therefore be compared extensionally with the earlier
table without reusing its cost or evaluating its entries.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

open GI.FiniteAlgebra.Transport Equiv
variable [DecidableEq P] {s b : ℕ} {main : CFSG}

structure Projective (main : CFSG) (d k r a b : ℕ) where
  run {p s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (F : Frame.{0,0} p P d) (h : F.Envelope k s) (u : Chief.FromCover F s)
    (hs : F.action.Simple) (hn : 0 < F.dimension)
    (B : F.Packing F.initial Chief.tablePower r) (e : Terminal main F r hs hn B)
    (x y : F.V) : Dispatch.Result (B.map '' F.projectiveSet x y) 0 (LogSquaredBudget a b s d)

variable (D : Projective main d k r a b) (C : Compact N r)
    (h : N.Envelope k s) (u : Chief.FromCover N s) (e : Ends main C) (v w : N.V)

def cell (i j : C.val.last.Row) :=
  D.run C.val.last.child (envelope C.val.last h) (source C.val.last u)
    C.val.last.simple C.val.last.positive C.val.packed e
    (C.val.last.row v i) (C.val.last.row w j)

def matrix := Vector.ofFn fun i => Vector.ofFn fun j =>
  let z := cell D C h u e v w i j
  (z.answer,z.work)

abbrev grid : Tables.Grid C.val.Local :=
  let z := matrix D C h u e v w
  ⟨C.val.last.reps.length,fun i j => ((z.get i).get j).1⟩

theorem agreement :
    Tables.entries (grid D C h u e v w).cell = Tables.entries (C.val.grid v w).cell := by
  funext i j
  rw [C.val.grid_exact]
  change answers ((matrix D C h u e v w)[i.val][j.val]).1 = _
  rw [matrix,Vector.getElem_ofFn,Vector.getElem_ofFn]
  exact (cell D C h u e v w i j).correct

def total := ∑ i : C.val.last.Row, ∑ j : C.val.last.Row,
  ((matrix D C h u e v w).get i |>.get j).2

theorem total_bound : total D C h u e v w ≤ N.dimension^2 * LogSquaredBudget a b s d := by
  have ht (i j : C.val.last.Row) :
      ((matrix D C h u e v w).get i |>.get j).2 ≤ LogSquaredBudget a b s d := by
    change ((matrix D C h u e v w)[i.val][j.val]).2 ≤ _
    rw [matrix,Vector.getElem_ofFn,Vector.getElem_ofFn]
    simpa using (cell D C h u e v w i j).bound
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left C.val.last.bound 2))
  simpa [total,Restriction.Row,sq,mul_assoc] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Finset.sum_le_sum (s := Finset.univ) fun j _ => ht i j)

end GI.LogSquared.Central
