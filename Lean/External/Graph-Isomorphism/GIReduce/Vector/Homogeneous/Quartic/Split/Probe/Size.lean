module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Vector.Homogeneous.Quartic.Split.Probe.Result
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Vector

@[expose] public section

/-!
# Uniform support and coordinate bounds for split probes

The cost allowance at the original frame bounds the simple dimension
at every reached vector task. Compressing the operator coordinates to
their rank prevents squaring an inherited width at each return.
-/

namespace GI.Vector.Homogeneous.Relative

noncomputable section

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Abelian.Types Module

variable {p d n u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {k : ℕ} {j : Internal d} {R : Frame j} {T : Raised.Plan}
    (models : GI.CFSG.Factors) (est : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (price : Mixed.Budget T k) (path : Mixed.Reached R k A.profile)

include price in
theorem probe_allowance :
    (Mixed.power k).eval (Scales.mk d).P j.measure ≤ Quartic.vectorSize T j := by
  have h := price.domain d j.measure
  rw [Mixed.packet,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul] at h
  rw [Quartic.vectorSize,OrbitSolver.domain,Monomial.substitute_eval,copySize]
  conv_rhs => rw [Monomial.eval,pow_zero,one_mul]
  exact (Nat.le_self_pow (by decide : 5 ≠ (0 : ℕ)) _).trans
    (h.trans ((Nat.le_self_pow (by decide : 15 ≠ (0 : ℕ)) _).trans
      (Nat.le_self_pow (by decide : 39 ≠ (0 : ℕ)) _)))

include price models est path in
theorem probe_degree : u ≤ Quartic.vectorSize T j :=
  (Mixed.Vector.bits_large (Fact.out : p.Prime).one_lt u).trans
    ((Mixed.Reached.full_mass path models est).trans (probe_allowance price))

variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq P]
    (S : Split.System A.linear A.top.ker I) (o : I)

include price models est path in
theorem child_probe_bounds (hn : N.Bounds (Quartic.vectorSize T j)) :
    (A.child S o).probeFrame.Bounds (Quartic.vectorSize T j) :=
  (A.child S o).probe_bounds (A.blockFrame_bounds S o hn) (A.child_roots S o hn)
    ((Nat.div_le_self _ _).trans (A.probe_degree models est price path))

theorem child_probe_roots (hn : N.Bounds n) : (A.child S o).probeInput.roots.length ≤ n^12 :=
  (A.child S o).probe_roots.le.trans (A.child_roots S o hn)

include models est in
theorem child_probe_edge {a : ℕ} (hb : 2 ≤ Fintype.card I) :
    Mixed.Edge d a A.profile (A.child S o).probeInput.profile :=
  Mixed.Vector.transfer models est
    ((A.child_section S o).trans (A.child S o).probe_section)
    (show Nat.card Unit ≤ Nat.card A.Q by rw [Nat.card_eq_fintype_card,Fintype.card_unit]; exact Nat.card_pos)
    hb (A.degree_positive S o) (A.degree_partition S o).le

end

end GI.Vector.Homogeneous.Relative
