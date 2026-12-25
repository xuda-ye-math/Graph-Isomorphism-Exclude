module

public import GIE.Lift.Output

@[expose] public section

/-! # One paid call per comparison, including an empty reply -/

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

namespace Batch

theorem post (S : CoprimeSolver) :
    Transform (fun b : Batch => pair b.input (b.task.output S))
      (fun b => Candidate.word (b.next S)) := by
  intro α Γ x w
  obtain ⟨a,r⟩ := readPair w
  let P i := ((x i).solve S).answer = none
  have b : Truth Γ P := Candidate.absent (r := fun i => ((x i).solve S).answer) r
  apply cases_word b
  · exact (Word.bit _ false).congr fun i => by dsimp only; rw [none_case _ S i.property]; rfl
  · let f := @Subtype.val α (fun i => ¬P i)
    let z (i : {i // ¬ P i}) := ((x (f i)).solve S).answer.get (Option.ne_none_iff_isSome.mp i.2)
    have e (i : {i // ¬ P i}) : ((x (f i)).solve S).answer = some (z i) :=
      (Option.some_get _).symm
    let q i := (x (f i)).live S (z i) (e i)
    have h : Word (Γ.reindex f) (fun i => (q i).input) := by
      apply (w.reindex f).congr
      intro i
      change pair (x (f i)).input (Candidate.record ((x (f i)).solve S).answer) =
        pair (x (f i)).input (Candidate.record (some (z i)))
      rw [e i]
    exact (Live.output q h).congr fun i => by change _ = Candidate.word ((x (f i)).next S); rw [success _ _ (e i)]; rfl

theorem routine {d : ℕ} {S : CoprimeSolver}
    (h : Routine (d+1) (fun b => b.q.t) Rows.Coset.input (fun b => b.output S)) :
    Routine d Batch.t input (fun b => Candidate.word (b.next S)) :=
  ((h.pull task).call input (fun _ w => w) ask).post (post S)

end Batch

end GIE.Lift
