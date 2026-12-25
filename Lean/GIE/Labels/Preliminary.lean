module

public import GIE.Labels.Profile

@[expose] public section

/-! # A callable list solver charging only the observed batch size -/

noncomputable section
namespace GIE.Labels

open GI GI.LogSquared.Feedback GI.FiniteAlgebra.Transport GIE.Machine
open GIE.Threshold

namespace Preliminary

def extra (b m : ℕ) := min b ((Nat.clog 2 (m+2))^2)
def exponent (b m : ℕ) := (Nat.clog 2 (b+2))^2 + extra b m

/-- Only the time parameter is padded. No padding is appended to a call. -/
def price (b m : ℕ) := padded (exponent b m)
def ceiling (b : ℕ) := padded ((Nat.clog 2 (b+2))^2 + b)

theorem mono (b : ℕ) : Monotone (price b) := by
  intro i j h
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ
    (Nat.sqrt_le_sqrt (Nat.add_le_add_left
      (min_le_min le_rfl (Nat.pow_le_pow_left
        (Nat.clog_mono_right 2 (Nat.add_le_add_right h 2)) 2)) _)))

theorem price_le (b m : ℕ) : price b m ≤ ceiling b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ
    (Nat.sqrt_le_sqrt (Nat.add_le_add_left (min_le_left ..) _)))

theorem lower (b m : ℕ) : exponent b m ≤ (Nat.clog 2 (price b m+2))^2 :=
  square_padded _

theorem positive (b m : ℕ) : 1 ≤ exponent b m :=
  (Nat.one_le_pow 2 _ (log_positive b)).trans (Nat.le_add_right ..)

theorem upper {b t : ℕ} (h : b ≤ t) (m : ℕ) :
    (Nat.clog 2 (max t (price b m)+2))^2 ≤ 9 * ((Nat.clog 2 (t+2))^2 + extra b m) := by
  rcases le_total t (price b m) with e|e
  · rw [max_eq_right e]
    exact (padding_price _ (positive b m)).trans (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.pow_le_pow_left (Nat.clog_mono_right 2
        (Nat.add_le_add_right h 2)) _) le_rfl))
  · rw [max_eq_left e]
    omega

/-- A callable specification on unmodified list inputs. The list algorithm
need only pay the log-squared width term and the smaller of the width
and the log-squared batch size. -/
structure Solver where
  answer : ∀ q : Instance, Candidate.Result q.b
  exact : ∀ q, answers (answer q) = {g | Matches q.left q.right g}
  short : ∀ q z, answer q = some z → z.generators.length ≤ q.b*q.b
  calls : ∃ p a c, ∀ q : Instance, Charge p 0 q.input (Candidate.record (answer q))
    (2^(a * exponent q.b q.peak) * (q.input.length+2)^c)

namespace Solver

variable (V : Solver)

theorem run : Routine 0 (fun q => price q.b q.peak) Instance.input
    (fun q => Candidate.record (V.answer q)) := by
  obtain ⟨p,a,c,h⟩ := V.calls
  refine ⟨p,a,c,fun q s hs hc => (h q s hs hc).mono ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (lower q.b q.peak)))

def port : Port where
  price := ceiling
  answer := V.answer
  exact := V.exact
  short := V.short
  run := V.run.raise fun q => price_le q.b q.peak

def schedule : Schedule V.port := ⟨price,mono,V.run⟩

end Solver

/-- A sharper list implementation also realizes the weaker contract. -/
def ofSharp (L : Port) (h : L.price = max 5) : Solver where
  answer := L.answer
  exact := L.exact
  short := L.short
  calls := by
    obtain ⟨p,a,c,w⟩ := L.run
    refine ⟨p,a*9,c,fun q s hs hc => (w q s hs hc).mono ?_⟩
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    rw [h,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    change (Nat.clog 2 (max 5 q.b + 2))^2 ≤ 9 * exponent q.b q.peak
    rcases le_total 5 q.b with e|e
    · rw [max_eq_right e]
      unfold exponent
      omega
    · rw [max_eq_left e,show (Nat.clog 2 (5+2))^2 = 9 by decide]
      exact Nat.le_mul_of_pos_right _ (positive ..)

end Preliminary

end GIE.Labels
