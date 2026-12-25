module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Vector.Homogeneous.Quartic.Split.Frame
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Transfer

@[expose] public section

/-!
# Homogeneous data at each actual vector child

The advertised child dimension is the dimension of a single simple
constituent. The same original point set, kernel support and top remain
valid after restriction. The new kernel is a section of the denoted
parent kernel, independently of the size of the invisible denominator.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.Abelian GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split
open Module

variable {p d n u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I)

open GI.Faithful.Ordinary.Frame.Mixed

variable [Fintype I] [DecidableEq I] [DecidableEq P] (i : I)

def child : Relative (A.blockFrame S i) (u / Fintype.card I) w t where
  G := S.Local A.topProjection i
  finite := Finite.of_surjective _ (S.joint A.topProjection i).rangeRestrict_surjective
  Q := A.Q
  denote := A.jointCover S i
  onto := A.jointCover_onto S i
  bounded := A.jointClass S i
  top := S.read A.topProjection i
  projects := S.read_onto A.topProjection i A.model.choose
  linear := S.localLinear A.topProjection i
  acts := A.joint_action S i
  faithful := A.block_faithful S i
  model := A.child_model S i
  positive := A.degree_positive S i
  output := A.blockTop S i
  localPart := A.blockLocal S i
  supported := A.block_supported S i
  reads := A.block_reads S i
  roots := A.blockRoots S i
  kernel := A.blockRoots_exact S i

theorem child_roots (h : N.Bounds n) : (A.child S i).roots.length ≤ n^12 :=
  (A.blockRoots_short S i).trans ((Nat.pow_le_pow_left h.degree 2).trans_eq
    (pow_mul _ 6 2).symm)

theorem child_section :
    IsSection A.top.ker (A.child S i).top.ker := S.kernel_section A.topProjection i

theorem child_edge (models : GI.CFSG.Factors) (est : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    {e : ℕ} (hb : 2 ≤ Fintype.card I) :
    Edge d e A.profile (A.child S i).profile :=
  Vector.transfer models est (A.child_section S i) (le_refl _) hb
    (A.degree_positive S i) (A.degree_partition S i).le

theorem child_mass : Fintype.card I * (A.child S i).profile.mass = A.profile.mass := by
  change Fintype.card I * (u / Fintype.card I * Nat.clog 2 p) = u * Nat.clog 2 p
  rw [← Nat.mul_assoc,A.degree_partition S i]

theorem child_drop (hb : 2 ≤ Fintype.card I) : (A.child S i).profile.mass < A.profile.mass := by
  have hp := A.degree_positive S i
  have hn := hp.trans_le (Vector.bits_large (Fact.out : p.Prime).one_lt _)
  change 0 < (A.child S i).profile.mass at hn
  rw [← A.child_mass S i]
  exact (show (A.child S i).profile.mass < 2 * (A.child S i).profile.mass by omega).trans_le
    (Nat.mul_le_mul_right _ hb)

end GI.Vector.Homogeneous.Relative
