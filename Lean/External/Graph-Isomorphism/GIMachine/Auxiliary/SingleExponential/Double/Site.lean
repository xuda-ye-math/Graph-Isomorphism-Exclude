module

public import GIMachine.Auxiliary.SingleExponential.Double.Basis
public import GIReduce.Auxiliary.SingleExponential.Projection.Union
public import GIReduce.Auxiliary.SingleExponential.Projection.Pull
public import GIReduce.Auxiliary.SingleExponential.Projection.Choice
public import GITheory.Auxiliary.SingleExponential.Projection.Down

@[expose] public section

/-!
# A local translated comparison on its inherited forest

Charge eight times the dimension over the prime field. The spare
step permits a normalized orbit entry to invoke an ordinary comparison
after conversion. The solution set and the label order are unchanged.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection

namespace Job

variable (j : Job)

abbrev charged : Instance :=
  { j.read with M := 8 * j.dimension, hM := Nat.mul_pos (by decide) j.read.hM }

theorem width_le : j.q.n ≤ j.dimension := by
  rw [j.dimension_eq]
  exact Nat.le_mul_of_pos_right _ j.positive_degree

scoped instance primeA : Algebra (ZMod j.p) j.A :=
  Algebra.compHom j.A (algebraMap (ZMod j.p) j.F)

scoped instance primeB : Algebra (ZMod j.p) j.B :=
  Algebra.compHom j.B (algebraMap (ZMod j.p) j.F)

scoped instance actionTowerA : IsScalarTower (ZMod j.p) j.Aᵐᵒᵖ j.V :=
  ⟨fun r a x => smul_assoc (algebraMap (ZMod j.p) j.F r) a x⟩

scoped instance actionTowerB : IsScalarTower (ZMod j.p) j.Bᵐᵒᵖ j.V :=
  ⟨fun r b x => smul_assoc (algebraMap (ZMod j.p) j.F r) b x⟩

abbrev firstBasis : Basis (Fin j.m) (ZMod j.p) j.A :=
  j.a.map (opLinearEquiv (ZMod j.p)).symm

abbrev secondBasis : Basis (Fin j.l) (ZMod j.p) j.B :=
  j.c.map (opLinearEquiv (ZMod j.p)).symm

scoped instance baseA : Module.Finite (ZMod j.p) j.A := Module.Finite.of_basis j.firstBasis
scoped instance baseB : Module.Finite (ZMod j.p) j.B := Module.Finite.of_basis j.secondBasis
scoped instance baseV : Module.Finite (ZMod j.p) j.V := Module.Finite.of_basis j.b
scoped instance finiteF : Finite j.F := Module.finite_of_finite (ZMod j.p)
scoped instance finiteG : Finite j.G := Finite.of_injective _ j.q.faithful
scoped instance finiteA : Module.Finite j.F j.A := Module.Finite.of_basis j.q.a
scoped instance finiteB : Module.Finite j.F j.B := Module.Finite.of_basis j.q.c
scoped instance finiteV : Module.Finite j.F j.V := Module.Finite.of_basis j.q.b
scoped instance finiteVectors : Finite j.V := Module.finite_of_finite j.F
scoped instance finiteOperators : Finite (RowEnd (ZMod j.p) j.V) := row_finite _ _

end Job

open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

structure Site where
  j : Job
  x : Frame Forest.history j.charged
  lift : Choice j.q.P.D.action
  signed : Signed (j.q.P.D.action.comap x.K.subtype)

namespace Site

variable (w : Site)

abbrev group := w.x.K
abbrev source := w.j.q.source
abbrev target := (w.lift.action.act w.x.z).symm w.j.q.target
abbrev localPair := Signed.pair (ZMod w.j.p) (w.j.q.P.pull w.x.K.subtype) w.signed
abbrev goal := {g : w.x.K | g.val * w.x.z ∈ w.j.charged.T}

theorem exact : w.localPair.solutions w.source w.target = w.goal :=
  Signed.translated (ZMod w.j.p) w.j.q.P w.x.K w.lift w.signed w.source w.j.q.target w.x.z

theorem restored :
    (fun g : w.x.K => g.val * w.x.z) '' w.localPair.solutions w.source w.target =
      w.x.solutions := by
  rw [w.exact]
  exact w.j.charged.restore _ _

def reject (he : w.localPair.solutions w.source w.target = ∅) : w.x.Restriction :=
  .empty (w.restored.symm.trans (by rw [he,Set.image_empty]))

def accept (ha : w.localPair.solutions w.source w.target = Set.univ) : w.x.Restriction := by
  refine .full ?_
  intro g hg
  let t : w.x.K := ⟨g*w.x.z⁻¹,hg⟩
  have h : t ∈ w.goal := w.exact ▸ (ha.symm ▸ Set.mem_univ t)
  change g*w.x.z⁻¹*w.x.z ∈ w.j.charged.T at h
  rwa [inv_mul_cancel_right] at h

def fixed (constant : ∀ g, g ∈ w.localPair.solutions w.source w.target ↔
      1 ∈ w.localPair.solutions w.source w.target)
    (ok : Bool) (test : ok ↔ 1 ∈ w.localPair.solutions w.source w.target) :
    w.x.Restriction :=
  if h : ok then w.accept (Set.eq_univ_of_forall fun g => (constant g).mpr (test.mp h))
  else w.reject (Set.eq_empty_of_forall_notMem fun g e => h (test.mpr ((constant g).mp e)))

end Site

end GI.RAM.Auxiliary.SingleExponential.Double
