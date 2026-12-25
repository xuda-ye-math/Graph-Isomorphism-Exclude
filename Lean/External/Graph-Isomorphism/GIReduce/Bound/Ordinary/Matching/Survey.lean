module

public import GIReduce.Bound.Ordinary.Matching.Walk
public import GIReduce.Bound.Ordinary.Layers.Survey

@[expose] public section

/-!
# Forward charges on the extended search

The last unsuccessful attempt pays the same pretest charge as a
successful wide step. Narrow steps retain their original scan.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Bound GI.Faithful.Layer GI.Simple GI.Tables

variable {d a b : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {c q : Rules} {ord : ExceptionalOrder.{0} d a} {r : Rates}
    {B U : Slice (j.single hd).J}

def Step.scan (e : ℕ) : Step F hd c ord B U → ℕ
  | .prior m => m.scan a
  | .matched w _ _ => pretestFee F w ord e

def Failure.scan (e : ℕ) : Failure F hd c ord B U → ℕ
  | .vector .. => 0
  | .chief w _ _ => pretestFee F w ord e

def survey (e : ℕ) : {B : Slice (j.single hd).J} → Chain F hd c ord B → ℕ
  | _, .done p _ => (j.single hd).stairFee p e 0
  | _, .stop p h => (j.single hd).stairFee p e 0 + h.reason.scan e
  | _, .step p _ m next => survey e next + ((j.single hd).stairFee p e 0 + m.scan e)

def scanPrice (a e : ℕ) := (Layers.backPrice e).plus (pretestPrice a e)

variable (s : Kit c q r j a b) (e : ℕ)

include s in
theorem Step.scan_price (m : Step F hd c ord B U) :
    m.scan e ≤ (pretestPrice a e).eval (Scales.mk d).F j.measure := by
  cases m with
  | prior v =>
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
      ((by decide : 2 ≤ 16).trans j.min_measure))
    exact (Layers.Mode.scan_price s.prior v).trans (Nat.le_add_right _ _)
  | matched w _ _ => exact pretest_bound F w ord e

theorem Failure.scan_price (m : Failure F hd c ord B U) :
    m.scan e ≤ (pretestPrice a e).eval (Scales.mk d).F j.measure := by
  cases m with
  | vector => exact Nat.zero_le _
  | chief w _ _ => exact pretest_bound F w ord e

include s in
theorem survey_price (P : Chain F hd c ord B) :
    survey e P ≤ P.rounds * (scanPrice a e).eval (Scales.mk d).F j.measure := by
  have hu := Monomial.plus_eval (Layers.backPrice e) (pretestPrice a e) (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure)
  induction P with
  | done p _ =>
    rw [survey,Layers.Path.rounds,one_mul]
    exact (Layers.run_price p e (Nat.zero_le _)).trans ((Nat.le_add_right _ _).trans hu)
  | stop p h =>
    rw [survey,Layers.Path.rounds,one_mul]
    exact (Nat.add_le_add (Layers.run_price p e (Nat.zero_le _))
      (Failure.scan_price e h.reason)).trans hu
  | step p z m next ih =>
    rw [survey,Layers.Path.rounds,Nat.succ_mul]
    exact Nat.add_le_add ih ((Nat.add_le_add (Layers.run_price p e (Nat.zero_le _))
      (Step.scan_price s e m)).trans hu)

end GI.Faithful.Ordinary.Matching
