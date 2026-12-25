module

public import GIReduce.Vector.Affine.Assembly.Nonprincipal
public import GIReduce.Bound.Inflation.Affine

@[expose] public section

/-!
# A common power for the nonprincipal request ledger

The exponent does not depend on the input degree or the size. The
quantity being bounded is the sum of the five types of requests and
the charged string computation. Arithmetic on rows or group elements
inside each request is outside this estimate.
-/

namespace GI.Vector.Affine.Job

open GI.Faithful GI.Faithful.Inflated GI.Tables GI.Tables.Fixed.Recognition GI.Primitive
open GI.Position.BudgetTest GI.FiniteAlgebra

variable {p d k s a c : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d}

def letterExponent := 2*alternatingConstant + 2700

theorem letter_le (d : ℕ) : Seed.Natural.letterCap d ≤ (Scales.mk d).F ^ letterExponent := by
  have hh : height (height d) ≤ loglogUp d := by
    unfold height loglogUp
    rw [Nat.add_comm 1 (Nat.log _ _),Nat.add_comm 1 (Nat.log _ _)]
    exact Nat.add_le_add_right (Nat.log_mono_right
      (Nat.add_le_add_right (Nat.log_mono_right (Nat.le_add_right _ _)) _)) _
  rw [Scales.F,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  change letterExponent * d * _ ≤ d * loglogUp d * letterExponent
  rw [Nat.mul_comm _ letterExponent,← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hh

def listingExponent := max cutoff (7*4) + 1

omit [DecidableEq P] in
theorem listing_le (hs : 16 ≤ s) (hn : Fintype.card P ≤ s^6) :
    listingBound d (Fintype.card P) ≤ projectedCap d s ^ listingExponent := by
  have hx : s ≤ projectedCap d s := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have h₂ : 2 ≤ projectedCap d s := by omega
  have he : d + 2 ≤ projectedCap d s := by
    have h := Binary.succ_le_pow d
    apply le_trans _ (Nat.mul_le_mul (Scales.mk d).W_le_F (by omega : 2 ≤ s))
    change d + 2 ≤ 2^d * 2
    omega
  have ht := Nat.pow_le_pow_left (Size.mul (Size.one h₂) (hn.trans (Nat.pow_le_pow_left hx _))) 4
  rw [← pow_mul] at ht
  exact Size.plus h₂ (Nat.pow_le_pow_left he _) ht

def firstExponent := max 12 (12 + (max 12 1 + 1)) + 1
def branchExponent (a k c : ℕ) :=
  max (max (max (max firstExponent listingExponent + 1) 12 + 1)
    (12 + (1 + letterExponent)) + 1) (Short.diagonalExponent a k c) + 1

theorem nonprincipal_power (x : Job N) (E : Short.Engine) (h : Simple.ExceptionalAut.{0} d a)
    (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
    (hc : E.algorithm.Priced c) (hq : AffineInput N k s) :
    (x.nonprincipal E h hs hn).2.total ≤ projectedCap d s ^ branchExponent a k c := by
  obtain ⟨hz,hp,hm,hP,hw,_,_⟩ := hq
  have hx : s ≤ projectedCap d s := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have h₂ : 2 ≤ projectedCap d s := by omega
  obtain ⟨hr,ht,hl,he,hb,hf⟩ := x.compute_bound E h hs hn (x.first hs hn) hc hz hp hm
  have hr' := hr.trans (Nat.pow_le_pow_left (hP.trans (Nat.pow_le_pow_left hx 6)) 2)
  rw [← pow_mul] at hr'
  have ht' := ht.trans (Size.mul hr' (Size.plus h₂
    (show Fintype.card P^2 ≤ projectedCap d s ^ 12 by
      rw [show 12 = 6*2 by decide,pow_mul]
      exact Nat.pow_le_pow_left (hP.trans (Nat.pow_le_pow_left hx _)) _)
    (Size.one (by omega : 1 ≤ projectedCap d s))))
  have ht₀ : N.dimension ≤ N.width := (echelon_length _ _).trans (le_max_right _ _)
  have he' := he.trans (Nat.pow_le_pow_left (ht₀.trans (hw.trans (Nat.pow_le_pow_left hx 6))) 2)
  rw [← pow_mul] at he'
  have hb' := hb.trans (Size.mul he' (Size.mul (Size.one h₂) ((letter_le d).trans
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega : 0 < s)) _))))
  exact Size.plus h₂ (Size.plus h₂ (Size.plus h₂
    (Size.plus h₂ (Size.plus h₂ hr' ht') (hl.trans (listing_le hz hP))) he') hb') hf

end GI.Vector.Affine.Job
