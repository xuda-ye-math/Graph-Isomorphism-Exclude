module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Nat.Basic

@[expose] public section

/-!
# A fixed number of consecutive tests

The only mutable data is an index. The assertion attached to the
index justifies the next test. An exit freezes the index, so that
the last read recovers precisely the first failed test. In particular
the loop never has to encode a continuation or a list of requests.
-/

set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Layers

inductive Trial (Z : Type*) (P : Prop)
  | stop (z : Z)
  | pass (proof : P)

structure Scan (Z : Type*) (n : ℕ) (P : ℕ → Prop) where
  start : P 0
  test : ∀ i, i < n → P i → Trial Z (P (i+1))

namespace Scan

variable {Z : Type*} {n : ℕ} {P : ℕ → Prop} (s : Scan Z n P)

abbrev State (n : ℕ) (P : ℕ → Prop) := {i : ℕ // i ≤ n ∧ P i}

def initial : State n P := ⟨0,Nat.zero_le n,s.start⟩

def tick (a : State n P) : State n P :=
  if h : a.val < n then
    match s.test a.val h a.property.2 with
    | .stop _ => a
    | .pass p => ⟨a.val+1,h,p⟩
  else a

theorem end_tick (a : State n P) (h : a.val = n) : s.tick a = a := by
  rw [tick,dite_eq_right (Nat.not_lt.mpr (le_of_eq h.symm))]

theorem stop_tick (a : State n P) (h : a.val < n) {z : Z}
    (e : s.test a.val h a.property.2 = .stop z) : s.tick a = a := by
  rw [tick,dite_eq_left h,e]

theorem pass_tick (a : State n P) (h : a.val < n) {p : P (a.val+1)}
    (e : s.test a.val h a.property.2 = .pass p) : (s.tick a).val = a.val+1 := by
  rw [tick,dite_eq_left h,e]

theorem frozen (k : ℕ) (a : State n P) (hk : n ≤ a.val+k) :
    let b := (s.tick)^[k] a
    ∀ h : b.val < n, ∃ z, s.test b.val h b.property.2 = .stop z := by
  induction k generalizing a with
  | zero =>
    intro b h
    exact (Nat.not_lt.mpr (show n ≤ b.val from hk) h).elim
  | succ k ih =>
    by_cases h : a.val < n
    · cases e : s.test a.val h a.property.2 with
      | stop z =>
        rw [Function.iterate_fixed (s.stop_tick a h e)]
        exact fun _ => ⟨z,e⟩
      | pass p =>
        rw [Function.iterate_succ_apply]
        apply ih
        rw [s.pass_tick a h e]
        omega
    · rw [Function.iterate_fixed (s.end_tick a (le_antisymm a.property.1 (Nat.le_of_not_lt h)))]
      exact fun ha => (h ha).elim

def last := (s.tick)^[n] s.initial

theorem stalled (h : s.last.val < n) :
    ∃ z, s.test s.last.val h s.last.property.2 = .stop z :=
  s.frozen n s.initial (Nat.le_add_left n _) h

def finish (ok : P n → Z) : Z :=
  if h : s.last.val < n then
    match e : s.test s.last.val h s.last.property.2 with
    | .stop z => z
    | .pass _ => False.elim (by
        obtain ⟨_,he⟩ := s.stalled h
        rw [he] at e
        contradiction)
  else ok ((le_antisymm s.last.property.1 (Nat.le_of_not_lt h)) ▸ s.last.property.2)

theorem success (ok : P n → Z) (e : s.last.val = n) :
    s.finish ok = ok (e ▸ s.last.property.2) := by
  rw [finish,dite_eq_right (Nat.not_lt.mpr (le_of_eq e.symm))]

theorem failure (ok : P n → Z) (h : s.last.val < n) {z : Z}
    (e : s.test s.last.val h s.last.property.2 = .stop z) : s.finish ok = z := by
  rw [finish,dite_eq_left h]
  split
  · next he => exact Trial.stop.inj (he.symm.trans e)
  next he => rw [e] at he; contradiction

end Scan
end GI.Auxiliary.SingleExponential.Layers
