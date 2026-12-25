module

public import Isomorphism.First.Quartic.First.Linear.Static
public import Isomorphism.First.Quartic.First.Linear.Determined

@[expose] public section

/-!
# Isolating the two static computations

The first routine acts on an internal presentation independently of
the frame or price rules. The prescribed quotient routine is called
only if this test has failed. Each has its own polynomial and charge.
-/

noncomputable section

namespace GI.Quartic.Large.Linear

open GI.RAM GI.RAM.FrameTable.Promotion GI.Faithful GI.Faithful.Ordinary

def attempt {d : ℕ} (j : Internal d) (hd : 5 ≤ d) (e : ℕ) :=
  match (j.tryLinear hd e).1 with
  | some a => true :: j.encodeReply a
  | none => [false]

structure Attempt (k e : ℕ) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (j : Internal d), j.Compact →
    ∀ s : State, Ports (6+(k+2)) s → s.reg 26 = Codec.nat.put d →
    RunsTo code (s.set 0 j.payload.encode) (s.set 0 (attempt j hd e))
      (A*(2+d+(j.tryLinear hd e).2+j.payload.encode.length)^b)

structure QuotientTest (k : ℕ) (c : Rules) (e : ℕ) (E : Domain) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (j : Internal d) (F : Frame j), F.Exact → E F → j.Compact →
    (j.tryLinear hd e).1 = none →
    ∀ s : State, Ports (6+(k+1)) s → s.reg 26 = Codec.nat.put d →
    RunsTo code (s.set 0 (shortWord F)) (s.set 0 (mark F hd c))
      (A*(2+d+F.actualFee hd e 0+(shortWord F).length)^b)

variable {k e : ℕ} {c : Rules} {E : Domain} (t : Attempt k e) (u : QuotientTest k c e E)

theorem probe_price {m n x : ℕ} (hx : 1 ≤ x) (hm : m ≤ x) (hn : n ≤ x) :
    60*x+t.A*m^t.b+u.A*n^u.b ≤ (60+t.A+u.A)*x^(1+t.b+u.b) := by
  rw [Nat.add_mul,Nat.add_mul]
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
    · apply Nat.mul_le_mul_left
      exact (Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right hx (by omega))
  · apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right hx (by omega))

def staticProbe : Probe k c e E where
  code := test (k+1) t.code u.code
  A := 60+t.A+u.A
  b := 1+t.b+u.b
  run := by
    intro d hd j F he hE hc s hs hd'
    let v := shortWord F
    let x := 2+d+fee F hd e+v.length
    let m := 2+d+(j.tryLinear hd e).2+j.payload.encode.length
    have hx : 1 ≤ x := by unfold x; omega
    have hv : v.length ≤ x := by unfold x; omega
    have hm : m ≤ x := by
      unfold m x v shortWord fee
      rw [wrap_length]
      omega
    have h := t.run d hd j hc _ (saved hs v)
      (by rw [State.set_other _ (by unfold slot; omega : 26 ≠ slot (k+1)),hd'])
    cases hh : (j.tryLinear hd e).1 with
    | some a =>
      simp only [attempt,hh] at h
      simp only [output,hh]
      apply (accept_run hs h).mono
      apply le_trans _ (probe_price t u hx hm le_rfl)
      change 24*v.length+24+t.A*m^t.b ≤ _
      omega
    | none =>
      simp only [attempt,hh] at h
      simp only [output,hh]
      have hn : 2+d+F.actualFee hd e 0+v.length ≤ x := by
        simp only [x,fee,hh,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
        omega
      apply (retry_run hs h (u.run d hd j F he hE hc hh s hs hd')).mono
      apply le_trans _ (probe_price t u hx hm hn)
      change 32*v.length+24+t.A*m^t.b+u.A*(2+d+F.actualFee hd e 0+v.length)^u.b ≤ _
      omega

end GI.Quartic.Large.Linear
