module

public import Isomorphism.SingleExponential.Auxiliary.Replay.Compare

@[expose] public section

/-!
# One physical frame for an adaptive restriction contract

The input tag selects an exact comparison or a restriction. A restriction
program reads the normal form and the ordered prefix only. The unseen
suffix occurs in the specification of the next command, never in an
input port. The root exponential allowance supplies each local counter.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion

universe u v

variable {C c : ℕ} {B : History C} {P : Type u} {read : P → Instance}
    {D : Contract.{u,v} B read c} {E : Encoding D}
    {α : Type} {Γ : Context α}

def HandlesInstruction (E : Encoding D) (Γ : Context α) (x : α → Node B read)
    (s : ∀ i, (x i).Instruction D.Normal c) : Prop :=
  ∀ seen todo : α → List D.Job,
    (∀ i, D.requests (x i) (s i) = seen i ++ todo i) →
    Archive.Records Γ (output D) seen →
    Word Γ (fun i => E.step (x i) (s i) (todo i))

def Restrictor (E : Encoding D) : Prop :=
  ∀ {α : Type} {Γ : Context α} {x : α → Node B read} (h : ∀ i, D.Normal (x i)),
    Visible E Γ x → Word Γ (fun i => E.normal (x i) (h i)) →
    HandlesInstruction E Γ x (fun i => D.restrict (x i) (h i))

namespace Encoding

variable (E : Encoding D)

private theorem compare_case (j : D.Job) (h : field (E.input j) 0 = 0) :
    ∃ x, j = .compare x := by
  cases j <;> simp_all [input]

private theorem restrict_case (j : D.Job) (h : ¬field (E.input j) 0 = 0) :
    ∃ x a, j = .restrict x a := by
  cases j <;> simp_all [input]

theorem degree {x : Node B read} {j : D.Job} (v : E.machine.Visit (.compare x) j) :
    (read (Contract.Job.node D j).p).degree ≤ (read x.p).degree := by
  have pres : D.Preserves (fun _ => 0) := fun _ _ _ _ => le_rfl
  induction v with
  | root => exact le_rfl
  | child _ h ih => exact (D.descend pres h).1.bounds.1.trans ih

end Encoding

theorem handles (inspect : Inspector E) (restrict : Restrictor E)
    {r : α → Node B read} (hb : Num Γ (fun i => 2 ^ (read (r i).p).degree)) :
    E.machine.Handles Γ (fun i => .compare (r i)) := by
  intro β Δ e k he j v seen todo cut hi log
  change Word Δ (fun i => E.input (j i)) at hi
  change Archive.Records Δ (output D) seen at log
  have budget := hb.pull e k he
  have bound : ∀ i, 2 ^ (read (Contract.Job.node D (j i)).p).degree ≤
      2 ^ (read (r (e i)).p).degree :=
    fun i => Nat.pow_le_pow_right (by decide) (E.degree (v i))
  let P := fun i => field (E.input (j i)) 0 = 0
  refine cases_word (P := P) (bit_isZero hi.headField) ?_ ?_
  · let f := @Subtype.val β P
    choose x eq using fun i : {i // P i} => E.compare_case (j (f i)) i.property
    have hw : Word (Δ.reindex f) (fun i => E.frame (x i)) := by
      apply (Replay.payload (hi.reindex f)).congr
      intro i
      simp only [Function.comp_apply,eq,Encoding.input,Replay.body_tag]
    have vis := Visible.of_frame (budget.reindex f)
      (fun i => by have g := bound (f i); rw [eq i] at g; exact g) hw
    have hc : ∀ i, D.comparisons (x i) (D.inspect (x i)) = seen (f i) ++ todo (f i) := by
      intro i
      have h := cut (f i)
      rw [eq i] at h
      exact h
    apply (compare vis (inspect vis) (seen ∘ f) (todo ∘ f) hc (log.reindex f)).congr
    intro i
    rw [eq i]
    rfl
  · let f := @Subtype.val β (fun i => ¬P i)
    choose x a eq using fun i : {i // ¬P i} => E.restrict_case (j (f i)) i.property
    have hw : Word (Δ.reindex f) (fun i => E.problem (x i) (a i)) := by
      apply (Replay.payload (hi.reindex f)).congr
      intro i
      simp only [Function.comp_apply,eq,Encoding.input,Replay.body_tag]
    have hh : Word (Δ.reindex f) (fun i => E.normal (x i) (a i)) :=
      (Replay.leading hw).congr fun i => by rw [Encoding.problem,Replay.part_wrap]
    have hf : Word (Δ.reindex f) (fun i => E.frame (x i)) :=
      (Replay.suffix hw).congr fun i => by rw [Encoding.problem,Replay.rest_wrap]
    have vis := Visible.of_frame (budget.reindex f)
      (fun i => by have g := bound (f i); rw [eq i] at g; exact g) hf
    have hc : ∀ i, D.requests (x i) (D.restrict (x i) (a i)) = seen (f i) ++ todo (f i) := by
      intro i
      have h := cut (f i)
      rw [eq i] at h
      exact h
    apply (restrict a vis hh (seen ∘ f) (todo ∘ f) hc (log.reindex f)).congr
    intro i
    rw [eq i,E.restrict_command]
    rfl

end GI.RAM.Auxiliary.SingleExponential.Adaptive
