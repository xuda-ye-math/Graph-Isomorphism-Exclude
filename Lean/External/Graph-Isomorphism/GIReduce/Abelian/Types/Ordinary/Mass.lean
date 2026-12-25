module

public import GIReduce.Abelian.Types.Ordinary.Chart
public import GITheory.Abelian.Preliminary.Label
public import GIReduce.Bound.Ordinary.Elementary.Mass
public import GIReduce.Abelian.Types.SparseFrame

@[expose] public section

/-!
# Common simple mass and the two principal budgets

A vector question is charged only for the simple type. The preliminary
question pays for one simple copy per label. Both budgets include the
rounding to an integral number of bits per scalar.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.Abelian.Preliminary

def baseType : q.Label F :=
  anchor q.leaf.frame (q.gamma F) q.leaf.simple q.leaf.positive

def typeWeight (a : q.Label F) := degree a * Nat.clog 2 (B.characteristic U)

def vectorMass := q.typeWeight F (q.baseType F)

def principalMass := (q.typeList F).length * q.vectorMass F

theorem common_mass (a : q.Label F) : q.typeWeight F a = q.vectorMass F :=
  congrArg (· * Nat.clog 2 (B.characteristic U)) (degree_eq q.leaf.simple a (q.baseType F))

theorem type_count_pos : 0 < (q.typeList F).length :=
  count_pos q.leaf.frame (q.gamma F) q.leaf.simple q.leaf.positive

theorem vector_pos : 0 < q.vectorMass F := by
  have hc : 0 < Nat.clog 2 (B.characteristic U) := by
    by_contra! h
    have he := Nat.le_pow_clog (by decide : 1 < 2) (B.characteristic U)
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at he
    exact v.prime.one_lt.not_ge he
  exact Nat.mul_pos (degree_pos _) hc

theorem principal_pos : 0 < q.principalMass F := Nat.mul_pos (q.type_count_pos F) (q.vector_pos F)

theorem total_mass :
    let _ := q.typeFintype F
    total (q.typeWeight F) = q.principalMass F := by
  let _ := q.typeFintype F
  change (∑ a, q.typeWeight F a) = _
  simp_rw [q.common_mass F]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,principalMass,q.type_count,
    Nat.card_eq_fintype_card]

theorem principal_order :
    q.principalMass F ≤ q.mass * Nat.clog 2 (B.characteristic U) := by
  unfold principalMass vectorMass typeWeight
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (row_mass q.leaf.frame (q.gamma F)
    q.leaf.simple q.leaf.positive (q.baseType F))

theorem round_scalars {p : ℕ} (hp : 1 < p) (n : ℕ) :
    n * Nat.clog 2 p ≤ 2 * Nat.clog 2 (p^n) := by
  have hs : 2 ^ Nat.clog 2 p ≤ p^2 := by
    rw [sq]
    exact (Binary.pow_clog_le hp).trans (Nat.mul_le_mul_right _ hp)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.mul_comm n,pow_mul]
  apply (Nat.pow_le_pow_left hs n).trans
  rw [← pow_mul,Nat.mul_comm 2 n,pow_mul,Nat.mul_comm 2 _,pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

theorem principal_mass :
    q.principalMass F ≤ 2 * Nat.clog 2 (Nat.card q.leaf.frame.V) := by
  rw [q.order]
  exact (q.principal_order F).trans (round_scalars v.prime.one_lt _)

end GI.Faithful.Ordinary.Elementary.Task
