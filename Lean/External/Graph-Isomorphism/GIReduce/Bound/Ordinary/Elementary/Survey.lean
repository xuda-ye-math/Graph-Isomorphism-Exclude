module

public import GIReduce.Bound.Ordinary.Elementary.Ticket
public import GIReduce.Bound.Ordinary.Matching.Survey

@[expose] public section

/-!
# Forward and reverse costs on the continued path

At an elementary obstacle the original pretest was free. The reverse
pass charges the complete large-layer tariff, including both orbit
tests and all affine cuts. All other edges retain their original cost.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion

open GI.Bound GI.Faithful.Layer GI.Simple GI.Tables

variable {d a b : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {c q : Rules} {ord : ExceptionalOrder.{0} d a} {r : Rates}
    {B U : Slice (j.single hd).J}

def Step.scan (e : ℕ) : Step F hd c ord B U → ℕ
  | .known m => m.scan e
  | .large .. => 0

def survey (e : ℕ) : {B : Slice (j.single hd).J} → Chain F hd c ord B → ℕ
  | _, .done p _ => (j.single hd).stairFee p e 0
  | _, .stop p h => (j.single hd).stairFee p e 0 + Matching.pretestFee F h.chief ord e
  | _, .step p _ m next => survey e next + ((j.single hd).stairFee p e 0 + m.scan e)

def branchPrice (a b e : ℕ) (r : Rates) :=
  (Matching.branchPrice a b e r).plus (Dispatch.price b)

def branchCalls (a : ℕ) (r : Rates) := (Matching.branchCalls a r).plus callPrice

variable (s : Matching.Kit c q r j a b) (e : ℕ)

include s in
theorem Step.scan_price (m : Step F hd c ord B U) :
    m.scan e ≤ (Matching.pretestPrice a e).eval (Scales.mk d).F j.measure := by
  cases m with
  | known w => exact Matching.Step.scan_price s e w
  | large => exact Nat.zero_le _

include s in
theorem survey_price (P : Chain F hd c ord B) :
    survey e P ≤ P.rounds * (Matching.scanPrice a e).eval (Scales.mk d).F j.measure := by
  have hu := Monomial.plus_eval (Layers.backPrice e) (Matching.pretestPrice a e) (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure)
  induction P with
  | done p _ =>
    rw [survey,Layers.Path.rounds,one_mul]
    exact (Layers.run_price p e (Nat.zero_le _)).trans ((Nat.le_add_right _ _).trans hu)
  | stop p h =>
    rw [survey,Layers.Path.rounds,one_mul]
    exact (Nat.add_le_add (Layers.run_price p e (Nat.zero_le _))
      (Matching.pretest_bound F h.chief ord e)).trans hu
  | step p z m next ih =>
    rw [survey,Layers.Path.rounds,Nat.succ_mul]
    exact Nat.add_le_add ih ((Nat.add_le_add (Layers.run_price p e (Nat.zero_le _))
      (Step.scan_price s e m)).trans hu)

theorem Step.priced (he : F.Exact) (m : Step F hd c ord B U) (z : (j.single hd).Pairs)
    (f : Ticket.Answers F hd q c.index) (hz : (j.single hd).ShortList z) :
    (m.run he s e z).localCost f ≤ (branchPrice a b e r).eval (Scales.mk d).F j.measure ∧
      ((m.run he s e z).requests f).length ≤ (branchCalls a r).eval (Scales.mk d).P j.measure := by
  have h := (by decide : 2 ≤ 16).trans j.min_measure
  have hl := Monomial.plus_eval (Matching.branchCalls a r) callPrice (Scales.mk d).P_pos h
  have hw := Monomial.plus_eval (Matching.branchPrice a b e r) (Dispatch.price b) (Scales.mk d).F_pos h
  cases m with
  | known w =>
    rw [run,Query.reindex_cost,Query.reindex_requests,List.length_map]
    obtain ⟨h₁,h₂⟩ := w.priced s e z (Ticket.old f) hz
    exact ⟨h₁.trans ((Nat.le_add_right _ _).trans hw),h₂.trans ((Nat.le_add_right _ _).trans hl)⟩
  | large hb hu v =>
    rw [run,Query.reindex_cost,Query.reindex_requests,List.length_map]
    exact ⟨(Call.priced he hb hu s.prior.affine s.prior.price z (Ticket.extra f)).trans
      ((Nat.le_add_left _ _).trans hw),
      (Call.count he hb hu s.prior.affine s.prior.price z (Ticket.extra f)).trans
      ((Nat.le_add_left _ _).trans hl)⟩

end GI.Faithful.Ordinary.Elementary.Completion
