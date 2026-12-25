module

public import GIReduce.Bound.Ordinary.Layers.Walk

@[expose] public section

/-!
# Search charges on both successful and blocked paths

The forward scan is charged before any question is asked. It
includes finding the simple coordinates used in the multiplicity
test, even for the last section of a blocked path.
-/

namespace GI.Faithful.Ordinary.Layers

open GI.Bound GI.Faithful.Layer GI.Faithful.Inflated

variable {d b : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {c q : Rules} {B U : Slice (j.single hd).J}

def Mode.scan (a : ℕ) : Mode F hd c B U → ℕ
  | .vector .. => 0
  | .chief w _ => preparation w a

def Failure.scan (a : ℕ) : Failure F hd c B U → ℕ
  | .vector .. => 0
  | .chief w _ => preparation w a

def survey (a e : ℕ) : {B : Slice (j.single hd).J} → Chain F hd c B → ℕ
  | _, .done p _ => (j.single hd).stairFee p e 0
  | _, .stop p h => (j.single hd).stairFee p e 0 + h.reason.scan a
  | _, .step p _ m next => survey a e next + ((j.single hd).stairFee p e 0 + m.scan a)

def scanPrice (a e : ℕ) := (backPrice e).plus (Perfect.coordinates a)

variable {a : ℕ} (s : Access c q j a b) (e : ℕ)

include s in
theorem Mode.scan_price (m : Mode F hd c B U) :
    m.scan a ≤ (Perfect.coordinates a).eval (Scales.mk d).F j.measure := by
  cases m with
  | vector => exact Nat.zero_le _
  | chief w _ => exact (Nat.le_add_right _ _).trans (Perfect.coordinate_price w s.order)

include s in
theorem Failure.scan_price (m : Failure F hd c B U) :
    m.scan a ≤ (Perfect.coordinates a).eval (Scales.mk d).F j.measure := by
  cases m with
  | vector => exact Nat.zero_le _
  | chief w _ => exact (Nat.le_add_right _ _).trans (Perfect.coordinate_price w s.order)

include s in
theorem survey_price (P : Chain F hd c B) :
    survey a e P ≤ P.rounds * (scanPrice a e).eval (Scales.mk d).F j.measure := by
  have hu := Monomial.plus_eval (backPrice e) (Perfect.coordinates a) (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure)
  induction P with
  | done p _ =>
    rw [survey,Path.rounds,one_mul]
    exact (run_price p e (Nat.zero_le _)).trans ((Nat.le_add_right _ _).trans hu)
  | stop p h =>
    rw [survey,Path.rounds,one_mul]
    exact (Nat.add_le_add (run_price p e (Nat.zero_le _)) (Failure.scan_price s h.reason)).trans hu
  | step p z m next ih =>
    rw [survey,Path.rounds,Nat.succ_mul]
    exact Nat.add_le_add ih ((Nat.add_le_add (run_price p e (Nat.zero_le _))
      (Mode.scan_price s m)).trans hu)

end GI.Faithful.Ordinary.Layers
