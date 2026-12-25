module

public import GIReduce.Bound.Quartic.Window.Observer
public import GIReduce.Bound.Window.Length

@[expose] public section

/-!
# Closed Luks procedure on the window wire format

Both the input and the answer use the existing serializer. The observed
trace pays for the procedure after all Schreier–Sims calls are replaced
by their verified implementations.
-/

namespace GI.Quartic.Window.Closed

open GI.Faithful.Window
open GI.Faithful.Window.Closed (inputType outputType input encode encode_length format_items permSize)
open GraphIso GraphIso.Cost GraphIso.Sims GraphIso.Solver GraphIso.TM
open GraphIso.Luks (luksBody)

abbrev solver := luksSolver

def entry (v : Ty → Type) (x : v inputType) :
    Prog Signature.empty (Ty.inst Ty.unit, outputType) v outputType :=
  (solveEntry Ty.unit v x).subst ssImpl

theorem entry_wf {v w : Ty → Type} (x : v inputType) (y : w inputType) :
    Prog.Wf true [⟨inputType, x, y⟩] (entry v x) (entry w y) :=
  (solveEntry_wf (D := Ty.unit) x y).subst ssImpl_wf

variable (q : Task)

def answer := ser outputType (output q)

theorem decode : Bridge.decode q (output q) = (algorithm.run q).1 := rfl

theorem execution : ∃ tr : Trace Signature.empty,
    Runs Ctx.empty.O (solver.proc Ty.denote) (entry Ty.denote (input q)) (output q) tr ∧
      tr.localCost ≤ (algorithm.run q).2 := by
  have hr := Bridge.observed_runs ssCtx (luksBody Ty.unit Ty.denote) (request q) (terminates q)
  obtain ⟨tr, htr, hc⟩ := Runs.subst ssImpl_implements hr (observed q (universal q)).2.1
  rw [Trace.cost_empty] at hc
  exact ⟨tr, htr, hc⟩

theorem answer_length : (answer q).length ≤ 16 * (q.n+1)^4 := by
  apply (format_items q (output q) (proper q).1 (proper q).2).trans
  unfold permSize
  nlinarith [Nat.zero_le (q.n^3), Nat.zero_le (q.n^4)]

theorem data_bound : (encode q).length + (answer q).length + 1 ≤ q.setup := by
  have h₂ : (q.n+1)^2 ≤ (q.n+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₄ : (q.n+1)^4 ≤ (q.n+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₁ : 1 ≤ (q.n+1)^6 := Nat.one_le_pow _ _ (by omega)
  apply (Nat.add_le_add_right (Nat.add_le_add (encode_length q) (answer_length q)) 1).trans
  rw [Task.setup, Nat.mul_add, Nat.mul_one, Nat.mul_assoc 16 _ q.gens.length,
    Nat.mul_comm _ q.gens.length, Nat.mul_assoc 60]
  omega

/-- The same closed program compiles for all inputs and group parameters. -/
theorem machine : ∃ tr : Trace Signature.empty,
    Runs Ctx.empty.O (solver.proc Ty.denote) (entry Ty.denote (input q)) (output q) tr ∧
    tr.localCost ≤ (algorithm.run q).2 ∧
    Nonempty (Turing.TM2OutputsInTime (toFinTM2 (mainProg solver entry) .inp .out)
      (encode q) (some (answer q))
      (mainPoly solver entry tr.localCost (encode q).length (answer q).length + 1)) := by
  obtain ⟨tr, hr, hc⟩ := execution q
  exact ⟨tr, hr, hc, ⟨main_tm solver entry entry_wf Ctx.empty.O
    (x := input q) (v := output q) (tr := tr) hr⟩⟩

end GI.Quartic.Window.Closed
