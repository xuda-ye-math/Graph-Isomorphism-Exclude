module

public import GIReduce.Bound.Height.Routes.Plan

@[expose] public section

/-!
# Immediate exits and positive recursive calls for upper edges

The test for reaching the top is applied before a recursive callback
is recorded. The directly closed case has an empty callback list and
uses only one short question in the original scope.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Route

open GI.Simple GI.Bound

variable {d a k copies : ℕ} {j u : Internal d} {F : Frame j} {ht : F.Exact}
    {hd : 5 ≤ d} {c : Rules} {r : Tables.Rates}
    (U : Stage.Resources a r c j) (recursiveCalls : F.Recalls ht hd k c)
    (H : Frame u) (edge : F.UpperEdge H copies) (hc : copies ≤ 4)

def upperVisits (ht : F.Exact) (hd : 5 ≤ d) (k : ℕ) : List (F.Pending ht hd k) :=
  if hn : H.Reached hd then [] else [.ordinary (.upper H edge hc hn)]

def upperProgram : F.ShortProgram c u.Reply :=
  F.exitOrContinue H hd r.operation edge.top.le (edge.exit_bits hc U)
    (fun hn => recursiveCalls (.ordinary (.upper H edge hc hn)))

theorem upperBudget (f : F.ShortAnswers c) :
    (upperProgram U recursiveCalls H edge hc).localCost f ≤
      (Stage.rowsWork a r).eval (Scales.mk d).F j.measure +
        ((upperVisits H edge hc ht hd k).map (fun p => (recursiveCalls p).localCost f)).sum ∧
    ((upperProgram U recursiveCalls H edge hc).requests f).length ≤
      (Stage.rowsCalls a r).eval (Scales.mk d).P j.measure +
        ((upperVisits H edge hc ht hd k).map (fun p => ((recursiveCalls p).requests f).length)).sum := by
  have hw : (Stage.exitWork a r.operation).eval (Scales.mk d).F j.measure ≤
      (Stage.rowsWork a r).eval (Scales.mk d).F j.measure := by
    refine le_trans ?_ (Stage.local_work a r j)
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_add_left _ _)
  have hq : 1 ≤ (Stage.rowsCalls a r).eval (Scales.mk d).P j.measure :=
    (by decide : 1 ≤ 2).trans ((Nat.le_add_left _ _).trans (Stage.local_calls a r j))
  have he := F.exit_priced H hd r.operation edge.top.le (edge.exit_bits hc U)
    (fun hn => recursiveCalls (.ordinary (.upper H edge hc hn))) f
    (work := ((upperVisits H edge hc ht hd k).map (fun p => (recursiveCalls p).localCost f)).sum)
    (calls := ((upperVisits H edge hc ht hd k).map (fun p => ((recursiveCalls p).requests f).length)).sum)
    (by intro hn; rw [upperVisits,dite_eq_right hn]; exact ⟨le_rfl,le_rfl⟩)
  exact ⟨he.1.trans (Nat.add_le_add_right ((edge.exit_work hd hc a r.operation).trans hw) _),
    he.2.trans (Nat.add_le_add_right hq _)⟩

def upper : Route a r recursiveCalls u.Reply u.Good H.taskMass 0 where
  program := upperProgram U recursiveCalls H edge hc
  visits _ := upperVisits H edge hc ht hd k
  valid f hf hr := by
    apply F.exit_exact H hd r.operation edge.top.le (edge.exit_bits hc U)
      (fun hn => recursiveCalls (.ordinary (.upper H edge hc hn))) f hf
    intro hn
    exact hr (.ordinary (.upper H edge hc hn)) (by simp [upperVisits,hn])
  count _ := by unfold upperVisits; split <;> simp
  charge _ := by
    unfold upperVisits
    split
    · simp
    exact le_rfl
  equations _ := by unfold upperVisits; split <;> exact le_rfl
  work f := (upperBudget U recursiveCalls H edge hc f).1
  calls f := (upperBudget U recursiveCalls H edge hc f).2

end GI.Faithful.Ordinary.Frame.Route
