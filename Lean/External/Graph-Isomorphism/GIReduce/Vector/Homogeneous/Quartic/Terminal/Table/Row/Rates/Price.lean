module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Row.Rates.Scale
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Compress.Result

@[expose] public section

/-!
# Uniform majorants for the terminal row service

Only the interface exponents for local work and request count depend
on the degree. The record size, auxiliary bound and cost of an operation
stay fixed. The two external monomials depend only on the construction.
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Faithful GI.Tables GI.Bound GI.Quartic

namespace Conversion

def height (a : ℕ) := max 1 a

def effort (op a : ℕ) := height a * Compress.fee op

end Conversion

open Conversion

def rates (op a d : ℕ) : GI.Tables.Rates where
  operation := op
  auxiliary := ⟨0,0⟩
  localPrice := {
    work := ⟨d * effort op a,effort op a⟩
    calls := ⟨units d * height a,height a⟩
    bits := ⟨0,Compress.bits⟩ }

def work (op a : ℕ) : Monomial := ⟨64 * effort op a,effort op a⟩

def calls (_op a : ℕ) : Monomial := ⟨2 * height a,height a⟩

namespace Conversion

theorem work_eval (op a d N : ℕ) :
    (rates op a d).mixed.work.eval (Scales.mk d).F N =
      (((Scales.mk d).F ^ d) ^ 64 * N) ^ effort op a := by
  change (Scales.mk d).F ^ (64 * (d * effort op a)) * N ^ effort op a = _
  rw [Nat.mul_left_comm 64,Nat.pow_mul,Nat.pow_mul,Nat.mul_pow]

theorem calls_eval (op a d N : ℕ) :
    (rates op a d).localPrice.calls.eval (Scales.mk d).P N =
      ((Scales.mk d).P ^ units d * N) ^ height a := by
  change (Scales.mk d).P ^ (units d * height a) * N ^ height a = _
  rw [Nat.pow_mul,Nat.mul_pow]

theorem work_lower (op a d N : ℕ) :
    amount d (height a) N ^ Compress.fee op ≤
      (rates op a d).mixed.work.eval (Scales.mk d).F N := by
  rw [work_eval,amount,← Nat.pow_mul]
  exact Nat.pow_le_pow_left
    (Nat.mul_le_mul_right N ((lower_work d).trans (Nat.le_self_pow (by decide) _))) _

theorem calls_lower (op a d N : ℕ) :
    amount d (height a) N ≤ (rates op a d).localPrice.calls.eval (Scales.mk d).P N := by
  rw [calls_eval]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right N (lower d)) _

end Conversion

theorem work_le (op a : ℕ) {d N : ℕ} (hd : 5 ≤ d) (_hN : 16 ≤ N) :
    (rates op a d).mixed.work.eval (Scales.mk d).F N ≤ (work op a).eval (workScale d) N := by
  rw [work_eval]
  change _ ≤ workScale d ^ (64 * effort op a) * N ^ effort op a
  rw [Nat.pow_mul,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right N
    (Nat.pow_le_pow_left (upper_work hd) 64)) _

theorem calls_le (op a : ℕ) {d N : ℕ} (hd : 5 ≤ d) (_hN : 16 ≤ N) :
    (rates op a d).localPrice.calls.eval (Scales.mk d).P N ≤
      (calls op a).eval (requestScale d) N := by
  rw [calls_eval]
  change _ ≤ requestScale d ^ (2 * height a) * N ^ height a
  rw [Nat.pow_mul,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right N (upper hd)) _

end GI.Vector.Homogeneous.Terminal.Row
