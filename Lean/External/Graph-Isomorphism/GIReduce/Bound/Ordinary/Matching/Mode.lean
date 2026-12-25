module

public import GIReduce.Bound.Ordinary.Matching.Path
public import GIReduce.Bound.Ordinary.Layers.Mode

@[expose] public section

/-!
# Executing one extended layer

An ordinary, vector or narrow chief step follows the old algorithm.
A wide step uses one compatible table and the chosen projection.
Both plans carry their actual request count and local cost forward.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Bound GI.Faithful.Layer GI.Simple GI.Tables

variable {d a b : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {c q : Rules} {ord : ExceptionalOrder.{0} d a} {r : Rates}
    {B U : Slice (j.single hd).J}

structure Kit (c q : Rules) (r : Rates) (j : Internal d) (a b : ℕ) where
  prior : Layers.Access c q j a b
  extra : Access c q r a j
  service : Tables.Reduction r d
  correct : service.Correct
  priced : service.Priced

def branchPrice (a b e : ℕ) (r : Rates) := (Layers.stepPrice a b e).plus (stepPrice a r)

def branchCalls (a : ℕ) (r : Rates) := (Monomial.mk 0 0).plus (calls r (extent a))

theorem count_positive (a : ℕ) (r : Rates) (j : Internal d) :
    1 + (calls r (extent a)).eval (Scales.mk d).P j.measure ≤
      (branchCalls a r).eval (Scales.mk d).P j.measure := by
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos ((by decide : 2 ≤ 16).trans j.min_measure))
  exact Nat.add_le_add (by simp [Monomial.eval]) le_rfl

namespace Step

variable (m : Step F hd c ord B U) (s : Kit c q r j a b) (e : ℕ)
    (z : (j.single hd).Pairs) (f : ∀ u : F.Request q, u.val.Reply)

def run : Layers.Dialogue F q (j.single hd).Pairs :=
  match m with
  | .prior v => v.run s.prior e z
  | .matched w hu h => play s.service (select F c w ord hu h) s.extra z

theorem valid (hz : (j.single hd).Valid U z) (hs : (j.single hd).ShortList z)
    (hf : ∀ u ∈ (m.run s e z).requests f, u.val.Good (f u)) :
    (j.single hd).Valid B ((m.run s e z).run f) := by
  cases m with
  | prior v => exact v.valid s.prior e z f hz hf
  | matched w hu h =>
    exact Matching.valid s.service (select F c w ord hu h) s.extra z f s.correct s.priced hz hs hf

theorem short : (j.single hd).ShortList ((m.run s e z).run f) := by
  cases m with
  | prior v => exact v.short s.prior e z f
  | matched w hu h => exact Matching.short s.service (select F c w ord hu h) s.extra z f

theorem priced (hz : (j.single hd).ShortList z) :
    (m.run s e z).localCost f ≤ (branchPrice a b e r).eval (Scales.mk d).F j.measure ∧
      ((m.run s e z).requests f).length ≤ (branchCalls a r).eval (Scales.mk d).P j.measure := by
  have hl := count_positive a r j
  have hw := Monomial.plus_eval (Layers.stepPrice a b e) (stepPrice a r)
    (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure)
  cases m with
  | prior v =>
    exact ⟨(v.priced s.prior e z f hz).trans ((Nat.le_add_right _ _).trans hw),
      (v.calls s.prior e z f).trans ((Nat.le_add_right _ _).trans hl)⟩
  | matched w hu h =>
    obtain ⟨h₁,h₂⟩ := step_bound s.service (select F c w ord hu h) s.extra z f s.priced hz
    exact ⟨h₁.trans ((Nat.le_add_left _ _).trans hw),h₂.trans ((Nat.le_add_left _ _).trans hl)⟩

end Step
end GI.Faithful.Ordinary.Matching
