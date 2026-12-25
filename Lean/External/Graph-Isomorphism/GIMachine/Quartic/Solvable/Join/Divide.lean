module

public import GIMachine.Quartic.Solvable.Join.Return
public import GIMachine.Quartic.Solvable.Cut.Result
public import GIMachine.Quartic.Solvable.Evaluate.Result
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Reading a split request and preparing its residual child

The incoming packet already contains the quotient input. Only the
success branch needs to decode the original rows and the cut, evaluate
generator displacements, and translate the target.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Control.Join

open Derivation Formula Image GI.FiniteAlgebra.Transport

open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Context α}

theorem read_divide (q : α → Division)
    (h : Word Γ (fun a => divide (q a).X (q a).C (q a).j (q a).high)) :
    Word Γ (fun a => (q a).high) ∧ Num Γ (fun a => (q a).j) ∧
      Input Γ (fun a => (q a).X) ∧ Word Γ (fun a => (q a).X.rows (q a).C.rows) := by
  unfold divide at h
  obtain ⟨high,body⟩ := Fields.split h
  obtain ⟨j,body⟩ := header body
  obtain ⟨packet,rows⟩ := Fields.split body
  exact ⟨high,j,Input.read packet,rows⟩

theorem failure (q : Division) (e : q.u = none) :
    continuation q.X q.C q.j q.u q.hu = done [false] := by
  obtain ⟨X,C,j,high,u,hu,out⟩ := q
  change u = none at e
  subst u
  rfl

theorem success (q : Division) (b : GeneratorCoset q.X.N.G)
    (e : q.u = some b) (hb : b.solutions = (q.X.x.onQuotient q.C).solutions) :
    continuation q.X q.C q.j q.u q.hu =
      join q.X.toFrame b.rep (tag q.j (q.X.residual q.C b hb).packet) := by
  obtain ⟨X,C,j,high,u,hu,out⟩ := q
  change GeneratorCoset X.N.G at b
  change b.solutions = (X.x.onQuotient C).solutions at hb
  change u = some b at e
  subst u
  rfl

theorem prepared (X : α → Job) (C : ∀ a, (X a).N.Cut)
    (b : ∀ a, GeneratorCoset (X a).N.G)
    (hb : ∀ a, (b a).solutions = ((X a).x.onQuotient (C a)).solutions)
    {j : α → ℕ} (hj : Num Γ j) (hi : Input Γ X)
    (hc : Word Γ (fun a => (X a).rows (C a).rows))
    (hr : Word Γ (fun a => reply (X a).act (some (b a)))) :
    Word Γ (fun a => join (X a).toFrame (b a).rep
      (tag (j a) ((X a).residual (C a) (b a) (hb a)).packet)) := by
  have low := hi.residual evaluates C hc b hb hr
  have rep := (parts (fun a => (X a).act) (fun a => some (b a)) hi.degree hr).2
  change Scan.Table Γ (fun a => (X a).act (b a).rep) at rep
  have packet := Fields.frame_word (hj.put.append low.packet)
  exact (Word.const Γ (Codec.nat.put 6)).append (packet.append (hi.degree.put.append rep))

theorem correct_divide (q : α → Division)
    (h : Word Γ (fun a => divide (q a).X (q a).C (q a).j (q a).high))
    (hr : Word Γ (fun a => reply (q a).X.act (q a).u)) :
    Word Γ (fun a => continuation (q a).X (q a).C (q a).j (q a).u (q a).hu) := by
  have test := absent (fun a => (q a).X.act) (fun a => (q a).u) hr
  refine Image.cases_word test ?_ ?_
  · exact (Word.const _ (done [false])).congr fun a => (failure (q a.val) a.property).symm
  · let T := {a // ¬ (q a).u = none}
    let f := @Subtype.val α (fun a => ¬ (q a).u = none)
    let w := fun a : T => q (f a)
    have someReply : ∀ a : T, ∃ b, (w a).u = some b := by
      intro a
      cases h : (w a).u with
      | none => exact (a.property h).elim
      | some b => exact ⟨b,rfl⟩
    choose b he using someReply
    have hb : ∀ a, (b a).solutions = ((w a).X.x.onQuotient (w a).C).solutions := by
      intro a
      have ht := (w a).hu
      rw [he a] at ht
      exact ht
    have hz : Word (Γ.reindex f) (fun a => reply (w a).X.act (some (b a))) :=
      (hr.reindex f).congr (fun a => congrArg (reply (w a).X.act) (he a))
    obtain ⟨_,hj,hi,hc⟩ := read_divide w (h.reindex f)
    exact (prepared (fun a => (w a).X) (fun a => (w a).C) b hb hj hi hc hz).congr
      fun a => (success (w a) (b a) (he a) (hb a)).symm

end GI.RAM.First.Quartic.Inflation.Solvable.Control.Join
