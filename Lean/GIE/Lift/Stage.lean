module

public import GIE.Lift.Move
public import GIE.Lift.Routine

@[expose] public section

/-! # An empty candidate is absorbing -/

noncomputable section
namespace GIE.Lift

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Occurrences GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}

namespace Stage

def input (q : Stage) :=
  Codec.nat.put q.n ++ (Codec.nat.put q.t ++ (Codec.nat.put q.k ++
    pair (Candidate.word q.old) (pair (labels q.F) (labels q.G))))

variable {x : α → Stage}

theorem pack (a : Num Γ (fun i => (x i).n)) (b : Num Γ (fun i => (x i).t))
    (c : Num Γ (fun i => (x i).k)) (d : Word Γ (fun i => Candidate.word (x i).old))
    (f : Given Γ (fun i => (x i).F)) (g : Given Γ (fun i => (x i).G)) :
    Word Γ (fun i => (x i).input) :=
  a.put.append (b.put.append (c.put.append (writePair d (writePair f g))))

def empty (q : Stage) := q.old = none

theorem check : Condition input empty := by
  intro α Γ f w
  exact Candidate.empty_bit (c := fun i => (f i).old)
    (readPair (readNat (readNat (readNat w).2).2).2).1

def active (q : {q // ¬ empty q}) : Batch :=
  q.val.batch (q.val.old.get (Option.ne_none_iff_isSome.mp q.2))

theorem routine {d : ℕ} {S : CoprimeSolver}
    (h : Routine d Batch.t Batch.input (fun b => Candidate.word (b.next S))) :
    Routine d Stage.t input (fun q => Candidate.word (q.output S)) := by
  apply Routine.branch empty check
  · apply Routine.poly
    intro α Γ f _
    apply (Word.bit _ false).congr
    intro i
    have e : (f i).1.old = none := (f i).2
    simp only [output,e]
    rfl
  · have e (q : {q // ¬ empty q}) :
        q.val.old = some ((active q).old) := (Option.some_get _).symm
    have a : Transform (fun q => q.val.input) (fun q => (active q).input) := by
      intro α Γ f w
      exact w.congr fun i => by simp only [input,e]; rfl
    exact ((h.pull active).pre a).congr fun q => by simp only [output,e]; rfl

end Stage

end GIE.Lift
