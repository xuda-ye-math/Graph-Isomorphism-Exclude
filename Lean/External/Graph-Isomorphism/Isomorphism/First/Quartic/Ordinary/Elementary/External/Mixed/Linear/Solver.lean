module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Regular

@[expose] public section

/-!
# Ordered solvable subspace transport on a bit machine

The uniform computation reads the row packet, derives its clock and
space reserve internally, and returns the full ordered generator
coset. The machine never receives a decomposition, a scalar witness
or an extra numeric bound. Its output is determined by the packet.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

open Formula Image GI.FiniteAlgebra Flow
open Solvable (reply)
open Solvable.Control (price room)
open Solvable.Derivation (Trace)

private theorem positive_answer {p D extra : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (E : Dispatch.Engine.{0,0,0} p P D extra) (σ : Dispatch.Selector.{0,0,0} p P)
    (N : Dispatch.Frame.{0,0,0} p P) (x : E.Job N)
    (hD : N.dimension ≤ D) (hn : 0 < N.dimension) :
    (E.solve σ N x hD).answer = (E.positive σ N x hn hD).answer := by
  simp only [Dispatch.Engine.solve, dite_eq_left hn, Dispatch.Result.relax]

private theorem zero_answer {p D extra : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (E : Dispatch.Engine.{0,0,0} p P D extra) (σ : Dispatch.Selector.{0,0,0} p P)
    (N : Dispatch.Frame.{0,0,0} p P) (x : E.Job N)
    (hD : N.dimension ≤ D) (hz : N.dimension = 0) :
    (E.solve σ N x hD).answer = (E.zero N x hz).answer := by
  simp only [Dispatch.Engine.solve, dite_eq_right (Nat.not_lt_of_ge hz.le), Dispatch.Result.relax]

private theorem Job.regular_ticket (Y : Job) (hn : 0 < Y.N.dimension) :
    Ticket Y (Reserve.root Y) (price (4*Y.N.dimension+2) (Y.N.dimension^30))
      (main Y) Y.run.answer := by
  have he : Y.run.answer =
      ((engine Y Y.N.dimension).positive (selector Y) Y.N Y.request hn le_rfl).answer :=
    positive_answer (engine Y Y.N.dimension) (selector Y) Y.N Y.request le_rfl hn
  rw [he]
  exact (Level.all (4*Y.N.dimension+2)).regular Y Y.N.dimension (Reserve.root Y)
    hn le_rfl (Reserve.initial Y) (Nat.le_succ _)

namespace Input

variable {α : Type} {Γ : Context α} {X : α → Job}

private theorem steps {n : α → ℕ} (count : Num Γ n) :
    Num Γ (fun a => price (4*n a+2) (n a^30)) := by
  have level := ((Num.const Γ 4).mul count).add (Num.const _ 2)
  exact (Solvable.Selection.power count 30).mul (((Num.const Γ 12).mul level).add (Num.const _ 12))

theorem zero (h : Input Γ X) (hn : ∀ a, (X a).N.dimension = 0) :
    Word Γ (fun a => reply (X a).act ((X a).request.zero
      (a := Dispatch.Rows.extraCost (X a).N.dimension) (hn a)).answer) := by
  apply ((Word.bit Γ true).append (Word.append h.toData.gens
    (Scan.Table.identity h.toData.degree))).congr
  intro a
  change _ = reply (X a).act (some ⟨(X a).N.gens,1⟩)
  simp only [reply,Option.map_some,GeneratorCoset.project,GI.Faithful.Payload.cosetCodec,
    Codec.pair,Codec.option,Codec.via,map_one]
  rfl

theorem positive (h : Input Γ X) (hn : ∀ a, 0 < (X a).N.dimension) :
    Word Γ (fun a => reply (X a).act (X a).run.answer) :=
  Trace.compute (R := valid) (Γ := Γ)
    (room := fun a => room (X a).toFrame (Reserve.root (X a)))
    (n := fun a => price (4*(X a).N.dimension+2) ((X a).N.dimension^30))
    (input := fun a => main (X a))
    (output := fun a => reply (X a).act (X a).run.answer)
    Flow.runs (Solvable.Selection.power (Reserve.root_num h) 50) (steps h.toData.dimension)
    ((Num.const Γ 1).put.append h.packet)
    (fun a => ((X a).regular_ticket (hn a)).trace)

end Input

theorem serves : Serves := by
  intro α Γ X h
  apply cases_word (bit_isZero h.toData.dimension)
  · let e := @Subtype.val α (fun a => (X a).N.dimension = 0)
    apply ((h.reindex e).zero (fun a => a.property)).congr
    intro a
    let Y := X (e a)
    exact congrArg (reply Y.act)
      (zero_answer (engine Y Y.N.dimension) (selector Y) Y.N Y.request le_rfl a.property).symm
  · exact (h.reindex Subtype.val).positive (fun a => Nat.pos_of_ne_zero a.property)

namespace Job

theorem transform : Labels.Transform packet reply :=
  fun X h => serves X (Input.read (X := X) h)

theorem program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (X : Job) (s : State), high k s →
      RunsTo (P k) (s.set 0 X.packet) (s.set 0 X.reply) (A * (X.packet.length + 1)^b) :=
  transform.program

/-- The complete ordered reply depends only on the input fields. -/
theorem reply_eq (X Y : Job) (he : X.packet = Y.packet) : X.reply = Y.reply := by
  obtain ⟨_,_,_,run⟩ := program
  let s : State := ⟨fun _ => [],fun _ => false⟩
  obtain ⟨_,hx,_⟩ := run 0 X s (fun _ _ => rfl)
  obtain ⟨_,hy,_⟩ := run 0 Y s (fun _ _ => rfl)
  rw [he] at hx
  have h := congrArg (fun t : State => t.reg 0) (hx.halts.unique hy.halts).2
  simpa only [State.set_here] using h

end Job

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM
