module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Site
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Trace.Level
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Control.Rules
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Control.Decide
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Scalar.Terminal
public import GIMachine.Quartic.Affine.Nonprincipal.Shorten
public import GIMachine.Quartic.Solvable.Batch.Result
public import GIMachine.Quartic.Solvable.Join.Result
public import GIMachine.Quartic.Solvable.Derivation.Result

@[expose] public section

/-!
# A polynomial bit computation of the solvable affine reply

The scalar and decomposition methods are fixed formulas. The stack
height, per-record capacity and total number of transitions are
computed from the initial packet alone. Every successful reply keeps
the ordered generator list of the effective selection algorithm.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Control

open Formula Image GI.RAM.Quartic.Aligned.Common
open Derivation (Runs)

theorem Positive.runs : Runs (accepts Positive.rule) := by
  apply forward_runs (fun x => x.X.packet) Positive.child Positive.out
  intro α Γ x hw
  have h := Input.read (X := fun a => (x a).X) hw
  exact select_word h _ (h.toData.choose (fun a => (x a).hn))

theorem Abelian.runs : Runs (accepts Abelian.rule) := by
  apply forward_runs (fun x => x.X.packet) Abelian.child (fun x => x.out)
  intro α Γ x hw
  have h := Input.read (X := fun a => (x a).X) hw
  exact simple_word h _ (h.toData.abelianChoice (fun a => (x a).hn) (fun a => (x a).ha))

theorem Narrow.runs : Runs (accepts Narrow.rule) := by
  apply forward_runs (fun x => narrowBody x.X x.k x.B) Narrow.child Narrow.out
  intro α Γ x hw
  have hk : Num Γ (fun a => (x a).k) := hw.headField.congr fun _ => field_zero _ _
  have tail : Word Γ (fun a => Driver.frame (Family.packet (x a).X.toFrame (x a).B) ++
      (x a).X.packet) := (hw.afterFields (Num.const _ 1)).congr fun _ => Restrict.after_one _ _
  obtain ⟨hb,hx⟩ := Fields.split tail
  exact reduce_word (Input.read (X := fun a => (x a).X) hx) (fun a => (x a).k)
    (fun a => (x a).B) hk hb

theorem Terminal.runs : Runs (accepts Terminal.rule) := by
  apply runs_of_range
  · intro α Γ x hw
    have h := Input.read (X := fun a => (x a).X) hw
    have ans := h.scalar evaluates Multiplicative.available (fun a => (x a).hs)
    exact (Word.bit Γ false).append (Affine.Nonprincipal.shorten (fun a => (x a).X.view)
      (fun a => ((x a).X.x.scalar (x a).hs).answer) h.toData.degree ans)
  · intro α Γ x l hc _ _
    apply (Word.const Γ []).congr
    intro a
    exact False.elim (Option.some_ne_none _ (hc a).symm)

theorem runs : Runs valid := by
  apply catalogue_runs
  intro i hi
  interval_cases i
  · exact leave_runs
  · exact Positive.runs
  · exact Abelian.runs
  · exact Narrow.runs
  · exact Terminal.runs
  · exact Join.runsDivide
  · exact Join.runs
  · exact Batch.runs

end GI.RAM.First.Quartic.Inflation.Solvable.Control

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula Image GI.FiniteAlgebra Control
open Derivation (Trace)

/- Separate elimination of the dimension test from the recursive computation.
The following identities are generic in the engine. The terminal and recursive
programs will only be instantiated after the test has been discharged. -/
private theorem positive_answer {p D : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (E : Dispatch.Engine.{0,0,0} p P D 0) (σ : Dispatch.Selector.{0,0,0} p P)
    (N : Dispatch.Frame.{0,0,0} p P) (x : E.Job N)
    (hD : N.dimension ≤ D) (hn : 0 < N.dimension) :
    (E.solve σ N x hD).answer = (E.positive σ N x hn hD).answer := by
  simp only [Dispatch.Engine.solve, dite_eq_left hn, Dispatch.Result.relax]

private theorem zero_answer {p D : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (E : Dispatch.Engine.{0,0,0} p P D 0) (σ : Dispatch.Selector.{0,0,0} p P)
    (N : Dispatch.Frame.{0,0,0} p P) (x : E.Job N)
    (hD : N.dimension ≤ D) (hz : N.dimension = 0) :
    (E.solve σ N x hD).answer = (E.zero N x hz).answer := by
  simp only [Dispatch.Engine.solve, dite_eq_right (Nat.not_lt_of_ge hz.le), Dispatch.Result.relax]

private theorem Job.regular_ticket (Y : Job) (hn : 0 < Y.N.dimension) :
    Ticket Y (Scale.root Y.toFrame) (price (4*Y.N.dimension+2) (Y.N.dimension^30))
      (main Y) Y.solve.answer := by
  have he : Y.solve.answer =
      ((engine Y Y.N.dimension).positive (selector Y) Y.N Y.x hn le_rfl).answer :=
    positive_answer (engine Y Y.N.dimension) (selector Y) Y.N Y.x le_rfl hn
  rw [he]
  exact (Level.all (4*Y.N.dimension+2)).regular Y Y.N.dimension (Scale.root Y.toFrame)
    hn le_rfl (Scale.fits Y.toFrame) (Nat.le_succ _)

namespace Input

variable {α : Type} {Γ : Context α} {X : α → Job}

private theorem steps {n : α → ℕ} (count : Num Γ n) :
    Num Γ (fun a => price (4*n a+2) (n a^30)) := by
  have level := ((Num.const Γ 4).mul count).add (Num.const _ 2)
  exact (Selection.power count 30).mul (((Num.const Γ 12).mul level).add (Num.const _ 12))

private theorem capacity {F : α → Frame} (h : Data Γ F) :
    Num Γ (fun a => room (F a) (Scale.root (F a))) :=
  Selection.power (Scale.root_num h) 50

theorem positive (h : Input Γ X) (hn : ∀ a, 0 < (X a).N.dimension) :
    Word Γ (fun a => reply (X a).act (X a).solve.answer) :=
  Trace.compute (R := valid) (Γ := Γ)
    (room := fun a => room (X a).toFrame (Scale.root (X a).toFrame))
    (n := fun a => price (4*(X a).N.dimension+2) ((X a).N.dimension^30))
    (input := fun a => main (X a))
    (output := fun a => reply (X a).act (X a).solve.answer)
    runs (capacity h.toData) (steps h.toData.dimension)
    ((Num.const Γ 1).put.append h.packet)
    (fun a => ((X a).regular_ticket (hn a)).trace)

end Input

theorem solver : Solver := by
  intro α Γ X h
  apply cases_word (bit_isZero h.toData.dimension)
  · let e := @Subtype.val α (fun a => (X a).N.dimension = 0)
    apply ((h.reindex e).zero (fun a => a.property)).congr
    intro a
    let Y := X (e a)
    exact congrArg (reply Y.act)
      (zero_answer (engine Y Y.N.dimension) (selector Y) Y.N Y.x le_rfl a.property).symm
  · exact (h.reindex Subtype.val).positive (fun a => Nat.pos_of_ne_zero a.property)

namespace Job

noncomputable def output (X : Job) := reply X.act X.solve.answer

theorem transform : Labels.Transform packet output :=
  fun X h => solver (Input.read (X := X) h)

theorem program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (X : Job) (s : State), high k s →
      RunsTo (P k) (s.set 0 X.packet) (s.set 0 X.output) (A * (X.packet.length + 1)^b) :=
  transform.program

/-- The complete ordered output depends only on the input fields. -/
theorem output_eq (X Y : Job) (he : X.packet = Y.packet) : X.output = Y.output := by
  obtain ⟨_,_,_,run⟩ := program
  let s : State := ⟨fun _ => [],fun _ => false⟩
  obtain ⟨_,hx,_⟩ := run 0 X s (fun _ _ => rfl)
  obtain ⟨_,hy,_⟩ := run 0 Y s (fun _ _ => rfl)
  rw [he] at hx
  have h := congrArg (fun t : State => t.reg 0) (hx.halts.unique hy.halts).2
  simpa only [State.set_here] using h

end Job
end GI.RAM.First.Quartic.Inflation.Solvable
