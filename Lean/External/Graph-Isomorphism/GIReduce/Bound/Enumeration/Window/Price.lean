module

public import GIModel.Enumeration
public import GIReduce.Bound.Inflation.Direct
public import GIReduce.Bound.Window.Bridge
public import GIReduce.Bound.Window.Actual.Charge

@[expose] public section

/-!
# Charging the full-window solver on short domains

The verified quasipolynomial algorithm uses the same permutations and binary
marks at every degree bound. In the proof we can therefore bound its charge
at the auxiliary degree d + ⌈log₂ N⌉. A power of the auxiliary exponential
then costs a fixed power of the work scale times a fixed power of N.
-/

namespace GI.Enumeration.Window

open GI.Faithful GI.Faithful.Window

variable {a b d N : ℕ} (e : ℕ) (x : Faithful.Input d)

def solve : x.Reply × ℕ := GI.Faithful.Window.apply Bridge.algorithm e x

theorem solve_correct : x.Good (solve e x).1 :=
  GI.Faithful.Window.correct Bridge.algorithm e x Bridge.correct

theorem paid :
    x.payload.encode.length + (x.encodeReply (solve e x).1).length ≤ (solve e x).2 ∧
    (task x).setup + (Bridge.algorithm.run (task x)).2 ≤ (solve e x).2 :=
  ⟨Actual.io_le Bridge.algorithm e x Bridge.correct, Actual.setup_le Bridge.algorithm e x⟩

/-- This constant occurs only in the proof of the price. -/
noncomputable def stringPower := Classical.choose Bridge.priced

theorem string_priced : Bridge.algorithm.Priced stringPower :=
  Classical.choose_spec Bridge.priced

noncomputable def directExponent (a e : ℕ) := exponent a stringPower e

noncomputable def shortExponent (a b e : ℕ) := directExponent (a+b) e * 2

theorem single_le (d : ℕ) : (Scales.mk d).W ≤ workScale d :=
  Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Scales.mk d).r_pos)

theorem direct_priced (hd : 5 ≤ d) (hn : x.degree ≤ (Scales.mk d).P ^ a) :
    (solve e x).2 ≤ workScale d ^ directExponent a e := by
  have hs : x.degree ≤ ceiling d a := hn.trans
    (Nat.pow_le_pow_right (Scales.mk d).P_pos (Nat.le_succ _))
  exact (priced Bridge.algorithm e x string_priced hd hs).trans
    (Nat.pow_le_pow_left (single_le d) _)

/-- The change of degree bound is a proof about the same serialized input.
It changes neither the task given to the solver nor its cost. -/
def atDegree (N : ℕ) : Faithful.Input (Inflated.degree d N) :=
  { x with classBound := x.classBound.increase (Inflated.le d N) }

theorem atDegree_task (N : ℕ) : task (atDegree x N) = task x := rfl

theorem atDegree_price (N : ℕ) : (solve e (atDegree x N)).2 = (solve e x).2 := rfl

theorem short_domain (hn : x.degree ≤ (Scales.mk d).P ^ a * (Nat.clog 2 N + 1) ^ b) :
    (atDegree x N).degree ≤ ceiling (Inflated.degree d N) (a+b) := by
  have ht := Inflated.index_base d N
  have hu : Nat.clog 2 N + 1 ≤ (Inflated.scale d N).P := by omega
  apply hn.trans
  rw [ceiling, Nat.add_assoc, Nat.pow_add _ a (b+1), Nat.pow_succ _ b]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Inflated.parameter d N) _)
    ((Nat.pow_le_pow_left hu _).trans (Nat.le_mul_of_pos_right _ (Inflated.scale d N).P_pos))

theorem inflated_le (hN : 16 ≤ N) :
    (Inflated.scale d N).W ≤ (workScale d * N) ^ 2 := by
  change 2 ^ (d + Nat.clog 2 N) ≤ _
  rw [Nat.pow_add, Nat.mul_pow]
  apply Nat.mul_le_mul ((single_le d).trans (Nat.le_self_pow (by decide) _))
  rw [Nat.pow_two]
  exact (Binary.pow_clog_le (by omega : 1 < N)).trans (Nat.mul_le_mul_right _ (by omega))

theorem small_priced (hd : 5 ≤ d) (hN : 16 ≤ N)
    (hn : x.degree ≤ (Scales.mk d).P ^ a * (Nat.clog 2 N + 1) ^ b) :
    (solve e x).2 ≤ workScale d ^ shortExponent a b e * N ^ shortExponent a b e := by
  rw [← atDegree_price e x N, ← Nat.mul_pow, shortExponent, Nat.mul_comm _ 2, Nat.pow_mul]
  exact (priced Bridge.algorithm e (atDegree x N) string_priced
    (Inflated.large hd N) (short_domain x hn)).trans (Nat.pow_le_pow_left (inflated_le hN) _)

end GI.Enumeration.Window
