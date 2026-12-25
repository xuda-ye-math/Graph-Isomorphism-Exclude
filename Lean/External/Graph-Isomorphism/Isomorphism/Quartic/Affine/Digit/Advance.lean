module

public import Isomorphism.Quartic.Affine.Digit.Endpoint
public import Isomorphism.Quartic.Affine.Digit.Update
public import Isomorphism.Quartic.Affine.Induced.Pull
public import Isomorphism.Quartic.Affine.Seed.Flow

@[expose] public section

/-!
# Execution of one digit inspection

A comparison is needed only when a generator moves the source. In that
case the ordered inspection gives the witness used to produce the
short-domain query. Keeping the live word as a frame over the call avoids
recomputing the selection to recover the subgroup, the target or the
accumulated right multiplier.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic.Aligned.Common
open GI.RAM.QuarticProjection.Inflation.Linear

variable {i : ℕ} {α : Type} {Γ : Context α} {E : Short.Engine}

namespace Witness

variable (z : Witness i)

def pending (E : Short.Engine) (q : z.M.G) :=
  Driver.frame (z.live q) ++ Solvable.reply z.groupAct (z.w.compare E).1

theorem moved_advance (E : Short.Engine) (q : z.M.G) :
    z.resume q (z.w.compare E).1 = z.advance E q := by
  rw [Case.advance,z.selected]

variable (e : α → Witness i) (q : ∀ a, (e a).M.G)

theorem prepare (solve : Solvable.Solver) (k : ℕ) :
    Flow k (fun a => (e a).d) (fun a => (e a).cap) (fun a => (e a).live (q a))
      (fun a => Driver.frame ((e a).live (q a)) ++ (e a).question.input) := by
  apply Seed.scaled (d := fun a => (e a).d) (N := fun a => (e a).N) i _ _
    (fun a => (e a).hd) (fun a => (e a).h.large)
  intro Δ hw hd _
  have t := Live.read (z := fun a => (e a).toCase) (q := q) hw
  have m := Marked.of_visible (z := e) t.basic hd
  exact (Fields.frame_word hw).append (m.question solve)

theorem finish (h : Word Γ (fun a => (e a).pending E (q a))) :
    Word Γ (fun a => (e a).advance E (q a)) := by
  unfold pending at h
  obtain ⟨hw,hr⟩ := Fields.split h
  have t := Live.read (z := fun a => (e a).toCase) (q := q) hw
  exact (Live.resume (z := e) t (fun a => ((e a).w.compare E).1) hr).congr fun a =>
    (e a).moved_advance E (q a)

theorem advance_run (solve : Solvable.Solver) (pull : Induced.Pulls i (1+i) E) (k : ℕ) :
    Flow k (fun a => (e a).d) (fun a => (e a).cap) (fun a => (e a).live (q a))
      (fun a => (e a).advance E (q a)) := by
  have call := (pull (fun a => (e a).question) (k+1)).framed (fun a => (e a).live (q a))
  have result := finish (E := E) e q (Restrict.input _)
  exact (prepare e q solve k).seq (call.seq (Flow.word result))

end Witness

theorem advances (solve : Solvable.Solver) (short : Descent.Intersections i (1+i) E) :
    Advances i E := by
  intro β z q k
  let b := fun a => (z a).moving
  have h := Live.read (z := z) (q := q) (Restrict.input _)
  refine (Flow.word h.classify).seq (Flow.branch b ?_ ?_)
  · let e : {a // b a = true} → Witness i := fun a =>
      ⟨z a.val,((z a.val).moved a.property).choose,((z a.val).moved a.property).choose_spec⟩
    exact Witness.advance_run e (fun a => q a.val) solve (Induced.pulls short) k
  · let f : {a // b a = false} → Case i := fun a => z a.val
    have t := Live.read (z := f) (q := fun a => q a.val) (Restrict.input _)
    exact Flow.word (t.terminate.congr fun a => ((f a).fixed_advance E (q a.val) a.property).symm)

end GI.RAM.First.Quartic.Inflation.Affine.Digit

