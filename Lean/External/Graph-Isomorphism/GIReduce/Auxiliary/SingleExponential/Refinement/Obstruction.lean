module

public import GIReduce.Auxiliary.SingleExponential.Refinement.Ground
public import GIReduce.Auxiliary.Radical.Obstruction

@[expose] public section

/-!
# Test the current coefficients inside the original residue ring

Use the images of the current ordered bases. There is no need to
choose another basis inside the residue algebra or compute a new
representation. A nonzero radical gives actual rows in this ring.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Refinement

open Module GI.FiniteAlgebra GI.Auxiliary.Residue GI.Auxiliary.Projection
open GI.Auxiliary.SingleExponential.Components

variable {F G O W : Type*} [Field F] [Group G] [Ring O] [Algebra F O]
    [Ring W] [Algebra F W]

open GI.Position.Batches GI.Auxiliary.Radical GI.Auxiliary.Common.Window

structure Cut (F : Type*) [Field F] {W : Type*} [Ring W] [Algebra F W] (Z : Set Wˣ) where
  rows : List W
  factor : Wˣ
  proper : ∃ x ∈ rowSpan F rows, ∃ y, x*y ∉ rowSpan F rows
  required : ∀ z ∈ Z, move (rowSpan F rows) z = move (rowSpan F rows) factor

namespace Cut

variable {Z : Set Wˣ} (d : Cut F Z)

def target := d.rows.map (LinearMap.mulRight F d.factor.val)

theorem forces (z : Wˣ) (hz : z ∈ Z) :
    move (rowSpan F d.rows) z = rowSpan F d.target := by
  rw [d.required _ hz,target,Coordinates.rowSpan_image]
  rfl

end Cut

namespace Offset

variable {P : Family F G O} (d : Offset P W)
    (a : IndexedBasis F P.coeff) (w : IndexedBasis F W)

abbrev basis := a.2.map d.map.equiv.toLinearEquiv

theorem basis_val (i : Fin a.1) :
    (d.basis a i).val = d.map.read (a.2 i).val := rfl

abbrev Rows := Obstruction.IdealRows d.map.algebra.range w.1

variable [Finite W] [IsSemisimpleRing W] [DecidableEq F] {p k : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] (u : Basis (Fin k) (ZMod p) F)

def test := Obstruction.test u w.2 (d.basis a)

def fails := ∃ o, d.test a w u = .bad o

theorem clear (h : ¬ d.fails a w u) : IsSemisimpleRing P.coeff := by
  apply d.map.semisimple.mp
  cases he : d.test a w u with
  | good e => exact e
  | bad o => exact (h ⟨o,he⟩).elim

end Offset

namespace State

variable [Finite O] {B : Ground F O W} {T : Set G} {Z : Set Wˣ} (s : State B T Z)

def rightCut (o : s.link.right.Rows B.residue) : Cut F Z where
  rows := o.list
  factor := s.link.right.factor
  proper := o.proper
  required z hz := by
    obtain ⟨a,p,r,h,e,_⟩ := s.link.covers z hz
    rw [← e]
    exact s.link.right.force o.required h.right

def leftCut (o : s.link.left.Rows B.residue) : Cut F Z where
  rows := o.list
  factor := s.link.left.factor
  proper := o.proper
  required z hz := by
    obtain ⟨a,p,r,h,_,e⟩ := s.link.covers z hz
    rw [← e]
    exact s.link.left.force o.required h.left

end State

end GI.Auxiliary.SingleExponential.Refinement
