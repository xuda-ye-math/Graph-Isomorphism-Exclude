module

public import GIE.Pasting.Constraints
public import GIE.Integration.Subsets

@[expose] public section

/-! # A complete core trial including every rejected branch -/

noncomputable section
namespace GIE.Pasting

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Actions

open GIE.Lift

variable {l d : ℕ} (S : Backend.Tables l)

theorem Link.routine :
    Routine d (fun x => x.a.b.t) Link.input (fun x => Candidate.record (x.solve S).answer) := by
  have h := (Box.routine (d := d+1) S).pull Link.box
  apply (h.call Link.input (Transform.refl Link.input) Link.make).post
  intro α Γ f w
  obtain ⟨u,v⟩ := readPair w
  obtain ⟨a,b⟩ := readPair (readPair u).1
  have hn := (Batch.visible (x := fun i => (f i).a.b) a).size
  have z := Candidate.read (z := fun i => (f i).a.z) hn b
  exact Subsets.place_word (G := fun i => Maps (f i).a.b.n)
    (H := fun i => (f i).box.G) (v := fun i => (f i).a.b.n) (fun _ => MonoidHom.id _)
    (fun i => (f i).box.D.embedding) (fun i => (f i).a.z.rep)
    (fun i => ((f i).box.solve S).answer) hn z.rep v

namespace Trial

def input (u : Trial) := pair u.q.input u.c.word

def dead (u : Trial) := u.q.old = none

abbrev Active := {u : Trial // ¬u.dead}

def old (u : Active) := u.1.q.old.get (Option.ne_none_iff_isSome.mp u.property)

theorem active (u : Active) : u.1.q.old = some (old u) := (Option.some_get _).symm

variable (R : CoprimeSolver)

def tape (u : Active) := pair u.val.input (Candidate.record (u.val.found R (old u)))

def failed (u : Active) := u.val.found R (old u) = none

def job (u : {z // ¬ failed R z}) := u.1.val.fixed R (old u.1)
  ((u.1.val.found R (old u.1)).get (Option.ne_none_iff_isSome.mp u.2)) (Option.some_get _).symm

theorem batch_input (u : Active) : (u.val.q.batch (old u)).input = u.val.q.input := by
  rw [Stage.input,active]
  rfl

theorem post :
    Routine d (fun u : Active => u.1.q.t) (tape R)
      (fun u => Candidate.record (u.1.runAt R S (old u))) := by
  apply Routine.branch (failed R)
  · intro α Γ f w
    exact Candidate.absent (r := fun i => (f i).1.found R (old (f i))) (readPair w).2
  · apply Routine.poly
    intro α Γ f _
    exact (Word.bit _ false).congr fun i => by
      dsimp only
      rw [missing _ _ _ (f i).property]
      rfl
  · have x := (Link.routine (d := d) S).pull (job R)
    refine (x.congr (z := fun u => Candidate.record (u.val.1.runAt R S (old u.val))) ?_).pre ?_
    · intro u
      rw [present _ R S (show u.val.1.found R (old u.val) = some (job R u).a.z
        from (Option.some_get _).symm)]
      rfl
    · intro α Γ f w
      obtain ⟨x,y⟩ := readPair w
      obtain ⟨a,b⟩ := readPair x
      exact writePair (writePair (a.congr fun i => (batch_input (f i).val).symm) (y.congr (fun i =>
        congrArg Candidate.record (Option.some_get _).symm))) b

variable {R}

theorem routine (h : SubsetProgram 20 R) :
    Routine d (fun u => u.q.t) input (fun u => Candidate.record (u.run R S)) := by
  apply Routine.branch dead
  · intro α Γ f w
    exact Stage.check (fun i => (f i).q) (readPair w).1
  · apply Routine.poly
    intro α Γ f _
    exact (Word.bit _ false).congr fun i => by
      simp only [run,show (f i).val.q.old = none from (f i).2]
      rfl
  · let q (u : Active) := u.val.q.batch (old u)
    have p := ((Rows.Coset.routine (k := 19) (Rows.routine h)).pull
      (fun u : Active => (q u).task)).reserve (d+1)
    have a : Transform (fun u : Active => u.val.input) (fun u => (q u).task.input) := by
      intro α Γ f w
      exact Batch.ask (fun i => q (f i)) ((readPair w).1.congr fun i => (batch_input _).symm)
    apply (p.call (fun u => u.1.input) (fun _ w => w) a).trans
    exact (post (d := d) S R).congr fun u => by simp only [run,active]; rfl

end Trial

end GIE.Pasting
