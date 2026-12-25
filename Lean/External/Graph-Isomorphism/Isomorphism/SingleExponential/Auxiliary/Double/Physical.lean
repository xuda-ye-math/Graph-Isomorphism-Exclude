module

public import Isomorphism.SingleExponential.Auxiliary.Double.Display
public import Isomorphism.SingleExponential.Auxiliary.Double.Root

@[expose] public section

/-!
# A physical span solver from the displayed two-correction recursion

Unequal ranks return the absent flag. Two zero spaces return the
compressed original generator list and the identity. All other
requests go through the square comparison. The final conversion
keeps the ordered list and representative of the answer.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches RestoreRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

namespace Job

variable (j : Job) (s : Double.Procedure)

abbrev sameRank := rowRank j.q j.q.source = rowRank j.q j.q.target
abbrev emptySpan := rowRank j.q j.q.source = 0
abbrev reduced := j.call (Double.reduction s)

theorem noMatch (h : ¬ j.sameRank) : (j.reduced s).answer = none := by
  change (Span.run j.q j.e (fun t => s (j.square t))).forget.answer = _
  erw [Span.run,dite_eq_right h]
  rfl

theorem emptyMatch (h : j.sameRank) (e : j.emptySpan) :
    (j.reduced s).answer = some ⟨compressWith j.q.member j.q.gens,1⟩ := by
  change (Span.run j.q j.e (fun t => s (j.square t))).forget.answer = _
  erw [Span.run,dite_eq_left h,dite_eq_left e]
  rfl

theorem positiveSquare (e : ¬ j.emptySpan) : 0 < j.pad.n := by
  have hp := (Nat.pos_of_ne_zero e).trans_le (rank_le j.q j.q.source)
  exact Nat.mul_pos hp hp

theorem squareMatch (h : j.sameRank) (e : ¬ j.emptySpan) :
    (j.reduced s).answer = (s (j.square (j.positiveSquare e))).answer := by
  change (Span.run j.q j.e (fun t => s (j.square t))).forget.answer = _
  erw [Span.run,dite_eq_left h,dite_eq_right e,Span.finish_answer]

end Job

namespace Access

variable {α : Type} {Γ : Formula.Context α} {x : α → Job} (h : Access Γ x)
    {s : Double.Procedure}
include h

theorem zero_reply (s : Double.Procedure) (r : ∀ i, (x i).sameRank)
    (e : ∀ i, (x i).emptySpan) :
    Word Γ (fun i => (x i).front ((x i).reduced s)) := by
  have compressed : PermList Γ (fun i =>
      (compressWith (x i).q.member (x i).q.gens).map (x i).u) := by
    exact Word.congr (h.generators.compressed h.size) fun i =>
      congrArg (Codec.permutation _).list.put (Window.compress_map (x i).u
        (x i).faithful (x i).q.member_spec groupMember_spec _)
  apply ((Word.bit Γ true).append (Word.append compressed (Scan.Table.identity h.size))).congr
  intro i
  rw [Job.front,(x i).emptyMatch s (r i) (e i)]
  change _ = true :: ((Codec.permutation _).list.put
    ((compressWith (x i).q.member (x i).q.gens).map (x i).u) ++
    (Codec.permutation _).put ((x i).u 1))
  rw [map_one]
  rfl

theorem square_reply (u : Double.Realizes s) (r : ∀ i, (x i).sameRank)
    (e : ∀ i, ¬ (x i).emptySpan) :
    Word Γ (fun i => (x i).front ((x i).reduced s)) := by
  let j := fun i => (x i).square ((x i).positiveSquare (e i))
  have w := u (h.square_display (fun i => (x i).positiveSquare (e i)))
  have restored := h.recode.reply (fun i => (s (j i)).answer) w
  exact restored.congr fun i => congrArg (Solvable.reply (x i).u)
    ((x i).squareMatch s (r i) (e i)).symm

theorem same_reply (u : Double.Realizes s) (r : ∀ i, (x i).sameRank) :
    Word Γ (fun i => (x i).front ((x i).reduced s)) := by
  apply cases_word (P := fun i => (x i).emptySpan) (bit_isZero h.source_rank)
  · let a := @Subtype.val α (fun i => (x i).emptySpan)
    exact (h.reindex a).zero_reply s (fun z => r (a z)) (fun z => z.property)
  · let a := @Subtype.val α (fun i => ¬ (x i).emptySpan)
    exact (h.reindex a).square_reply u (fun z => r (a z)) (fun z => z.property)

theorem reduced (u : Double.Realizes s) :
    Word Γ (fun i => (x i).front ((x i).reduced s)) := by
  apply cases_word (P := fun i => (x i).sameRank) h.both_ranks
  · let a := @Subtype.val α (fun i => (x i).sameRank)
    exact (h.reindex a).same_reply u (fun z => z.property)
  apply (Word.bit _ false).congr
  intro i
  rw [Job.front,(x i.val).noMatch s i.property]
  rfl

end Access

theorem Double.Realizes.physical {s : Double.Procedure} (u : Double.Realizes s) :
    Physical (Double.reduction s) := fun h => h.reduced u

end GI.RAM.Auxiliary.SingleExponential
