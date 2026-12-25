module

public import GIReduce.Bound.LogSquared.Central.Advance
public import GITheory.Bound.Cost.SmallDomain

@[expose] public section

/-! # The compact actions always fit the inherited width guard -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

theorem sixth (m : ℕ) : m^6 ≤ abelianCap m := by
  by_cases h : m ≤ 1
  · interval_cases m <;> simp [abelianCap]
  have t : 4 ≤ m^2 := Nat.pow_le_pow_left (by omega : 2 ≤ m) 2
  have z : 2 ≤ Nat.log 2 (m^2) := Nat.le_log_of_pow_le (by decide) t
  rw [show 6 = 2*3 from rfl,pow_mul,abelianCap]
  exact Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ z)

private theorem factor (n : ℕ) : 2 ^ Nat.clog 2 (n+1) ≤ 2 * (n+1) := by
  cases n with
  | zero => decide
  | succ n => exact Binary.pow_clog_le (by omega)

private theorem compare (b n : ℕ) (hb : 248^2 ≤ b) (hn : n ≤ 2*(b+1)) :
    max (2^34) (12*n) + max (2*248^2) n ≤ 2*((2*b)^2) := by
  have h : 248^2 * b ≤ b*b := Nat.mul_le_mul_right b hb
  rw [Nat.mul_pow,sq b]
  omega

theorem exponent : ShortClass.degreePower ≤ 2 * Chief.tablePower := by
  have h : CFSG.Scale.factor ≤ 2 * (CFSG.rootExponent+1) :=
    (factor _).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_max_right _ _)))
  exact (compare _ _ (le_max_left _ _) h).trans (Nat.mul_le_mul_left _ (le_max_right _ _))

theorem bound (hd : 5 ≤ d) : d^ShortClass.degreePower ≤ Job.Seed.cap d Chief.tablePower := by
  have ht : d^2 ≤ (Scales.mk d).P :=
    ((Nat.pow_le_pow_left (Nat.le_add_right d 2) 2).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))).trans
      (GI.Faithful.Enumeration.threshold_cubic hd)
  have h := Nat.pow_le_pow_right (by omega : 0 < d)
    (exponent.trans (Nat.mul_le_mul_left 2 (le_max_right 33 Chief.tablePower)))
  rw [pow_mul] at h
  exact h.trans (Nat.pow_le_pow_left ht _)

theorem fits (hd : 5 ≤ d) (m : ℕ) : Central.band d m ≤ unitWidth d Chief.tablePower m :=
  (Nat.add_le_add (sixth m) (bound hd)).trans
    ((Nat.le_add_right _ d).trans (Nat.le_succ _))

end GI.LogSquared.CentralRAM
end
