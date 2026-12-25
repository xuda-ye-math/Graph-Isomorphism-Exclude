module

public import GITheory.LogSquared.Models.Accepted
public import GITheory.Algebra.Finite.Fields
public import Mathlib.Algebra.Field.MinimalAxioms

@[expose] public section

/-!
# Arithmetic candidates in prime-field power coordinates
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open Module GI.LogSquared.Classical.Twist.Data

namespace PowerCode

abbrev Word (p a : ℕ) := Fin a → ZMod p

variable {p a : ℕ} [Fact p.Prime]

def residues (p : ℕ) : List (ZMod p) := (List.range p).map Nat.cast

def words (p a : ℕ) : List (Word p a) := tuples (residues p) a

theorem words_all (x : Word p a) : x ∈ words p a := by
  apply tuples_all _ _ x
  intro y
  exact List.mem_map.mpr ⟨y.val,List.mem_range.mpr (ZMod.val_lt y),ZMod.natCast_zmod_val y⟩

omit [Fact p.Prime] in
theorem words_length (p a : ℕ) : (words p a).length = p^a := by
  rw [words,tuples_size,residues,List.length_map,List.length_range]

def unitVector (i : Fin a) : Word p a := Pi.single i 1

/-- The last column is the coordinate vector of the next power. -/
def column (c : Word p a) (i : Fin a) : Word p a :=
  if h : i.val+1 < a then unitVector ⟨i.val+1,h⟩ else c

/-- Freeze each intermediate vector before it becomes the argument of
another companion step. The next dot products then read stored entries. -/
@[noinline] def storeVector (v : Word p a) : Word p a :=
  let xs := Array.ofFn v
  fun i => xs[i.val]'(by simp [xs])

omit [Fact p.Prime] in
theorem storeVector_eq (v : Word p a) : storeVector v = v := by
  funext i
  simp [storeVector]

def step (c x : Word p a) : Word p a := storeVector (∑ i : Fin a, x i • column c i)

def product (c x y : Word p a) : Word p a :=
  storeVector (∑ i : Fin a, x i • (step c)^[i.val] y)

variable {E : Type} [Field E] [Algebra (ZMod p) E] (b : Basis (Fin a) (ZMod p) E)

theorem coord_unit (i : Fin a) : b.equivFun.symm (unitVector i) = b i := by
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  simp only [unitVector,Pi.single_apply,Basis.equivFun_self,eq_comm]

theorem coord_column (z : E) (hb : ∀ i, b i = z^i.val) (i : Fin a) :
    b.equivFun.symm (column (b.equivFun (z^a)) i) = z * b i := by
  unfold column
  split
  · rw [coord_unit,hb,hb]
    exact pow_succ' _ _
  · rw [LinearEquiv.symm_apply_apply,hb,← pow_succ',show i.val+1 = a by omega]

theorem coord_step (z : E) (hb : ∀ i, b i = z^i.val) (x : Word p a) :
    b.equivFun.symm (step (b.equivFun (z^a)) x) = z * b.equivFun.symm x := by
  rw [step,storeVector_eq,map_sum,Basis.equivFun_symm_apply b x,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,coord_column b z hb,mul_smul_comm]

theorem coord_power (z : E) (hb : ∀ i, b i = z^i.val) (x : Word p a) (n : ℕ) :
    b.equivFun.symm ((step (b.equivFun (z^a)))^[n] x) = z^n * b.equivFun.symm x := by
  induction n with
  | zero => rw [Function.iterate_zero_apply,pow_zero,one_mul]
  | succ n ih => rw [Function.iterate_succ_apply',coord_step b z hb,ih,pow_succ',mul_assoc]

theorem coord_product (z : E) (hb : ∀ i, b i = z^i.val) (x y : Word p a) :
    b.equivFun.symm (product (b.equivFun (z^a)) x y) =
      b.equivFun.symm x * b.equivFun.symm y := by
  rw [product,storeVector_eq,map_sum,Basis.equivFun_symm_apply b x,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,coord_power b z hb,hb,smul_mul_assoc]

end PowerCode
end GI.LogSquared.Models

