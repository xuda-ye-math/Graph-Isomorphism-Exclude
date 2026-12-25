module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Engine
public import Isomorphism.SingleExponential.Auxiliary.Refinement.Test
public import Isomorphism.SingleExponential.Auxiliary.Refinement.Loop
public import Isomorphism.SingleExponential.Auxiliary.History.Descend

@[expose] public section

/-!
# The fixed comparison data for one layer

An obstruction is routed back to the same balanced record. The
coefficient dimensions are controlled by the faithful readout into
the original residue, even when the surrounding ring is much larger.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.SingleExponential.Model GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Refinement

namespace Reduction

structure Arena {w : Site} (t : w.Prepared) (r : t.Ready) (P : Prop) where
  O : Type
  [ring : Ring O]
  [alg : Algebra (ZMod w.j.p) O]
  [finite : Finite O]
  [dec : DecidableEq O]
  W : Type
  [mul : Ring W]
  [scalar : Algebra (ZMod w.j.p) W]
  [small : Finite W]
  [simple : IsSemisimpleRing W]
  B : Ground (ZMod w.j.p) O W
  T : Set w.x.K
  Z : Set Wˣ
  keeps : w.goal ⊆ T
  complete : T = Set.univ → P
  strict : B.space.1 < w.j.dimension
  room : B.ambient.1 ≤ w.j.dimension^4
  width : B.residue.1 < w.j.dimension
  cut : Cut (ZMod w.j.p) Z → t.equation.Obstacle (t.current r)

namespace Arena

attribute [instance] ring alg finite dec mul scalar small simple

variable {w : Site} {t : w.Prepared} {r : t.Ready} {P : Prop} (a : Arena t r P)

abbrev States := GI.Auxiliary.SingleExponential.Refinement.State a.B a.T a.Z

variable (s : a.States)

abbrev weight : ℕ := s.weight

abbrev Step (c : ℕ) := Change a.weight (Trial (t.Decision r c) P) s

def part (e : IsSemisimpleRing s.P.coeff) (b : IsSemisimpleRing s.R.coeff) :
    Components.Part w where
  W := a.O
  raw := {
    D := w.j.charged.D.letters
    π := w.j.charged.π.comp w.x.K.subtype
    inj := w.j.charged.D.inj.comp w.x.K.subtype_injective
    gens := w.x.localList
    top := w.x.local_top
    P := s.P
    R := s.R
    first := e
    second := b
    V := a.B.V
    invariant := s.invariant
    x := a.B.x
    y := s.y
    ambient := a.B.ambient
    vBasis := a.B.space
    aBasis := s.a
    bBasis := s.b }
  hm := a.strict.le
  room := a.room
  keeps := Set.Subset.trans a.keeps (le_of_eq s.exact.symm)

private theorem bound (A : Family (ZMod w.j.p) w.x.K a.O)
    (d : Reader A a.W) (b : IndexedBasis (ZMod w.j.p) A.coeff) :
    b.1 < w.j.dimension := by
  let _ := Module.Finite.of_basis a.B.residue.2
  have h := LinearMap.finrank_le_finrank_of_injective (f := d.algebra.toLinearMap) d.injective
  rw [finrank_eq_card_basis b.2,finrank_eq_card_basis a.B.residue.2,
    Fintype.card_fin,Fintype.card_fin] at h
  exact h.trans_lt a.width

theorem rightSize : s.a.1 < w.j.dimension := a.bound s.P s.link.right.map s.a

theorem leftSize : s.b.1 < w.j.dimension := a.bound s.R s.link.left.map s.b

theorem full (e : IsSemisimpleRing s.P.coeff) (b : IsSemisimpleRing s.R.coeff)
    (h : (a.part s e b).q.goal = Set.univ) : P := a.complete (s.exact.symm.trans h)

end Arena
end Reduction

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
