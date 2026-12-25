module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Weight

@[expose] public section

/-!
# A split ledger from the actual typed requests

Ordinary labels in this ledger denote local work only. A vector
row can visit any smaller task charged at vector rate. An attached
row pays only the preliminary rate, and must have preliminary
destinations. The order of the visits is immaterial.
-/

noncomputable section

namespace GI.Tasks.Branch.Series

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (fun z : R.Request C => z.val.Reply) x}
    {I α : Type} {Reply : I → Type}
    (S : Series go Reply) (f : R.ShortAnswers C)

variable (tag : I → Kind) (l : List I)

def attachments := l.filter fun z => decide (tag z = .preliminary)

def vectors := l.filter fun z => decide (tag z = .vector)

structure SplitLedger (b : ℕ) : Prop where
  two : 2 ≤ b
  small : ∀ z ∈ l, tag z = .ordinary → S.mass z = 0
  kind : ∀ z ∈ l, tag z = .preliminary →
    ∀ y ∈ (S.part z).visits f, (B.label (B.next x y)).kind = .preliminary
  single : (attachments tag l).length ≤ 1
  main : ∀ z ∈ l, tag z = .preliminary → (S.mass z:ℝ) ≤ B.mass x
  count : (vectors tag l).length ≤ b^2
  split : ∀ z ∈ l, tag z = .vector → (b:ℝ) * S.mass z ≤ B.mass x

theorem weighted_rows (hr : ∀ z ∈ l, S.guard z)
    (hl : ∀ z ∈ l, tag z = .ordinary → S.mass z = 0)
    (hp : ∀ z ∈ l, tag z = .preliminary →
      ∀ y ∈ (S.part z).visits f, (B.label (B.next x y)).kind = .preliminary) :
    (l.map (S.weight f)).sum ≤
      ((attachments tag l).map (fun z => (S.mass z:ℝ)^4)).sum +
        4 * ((vectors tag l).map (fun z => (S.mass z:ℝ)^4)).sum := by
  induction l with
  | nil => simp [attachments,vectors]
  | cons z l ih =>
    have ht := ih (fun i hi => hr i (List.mem_cons_of_mem _ hi))
      (fun i hi => hl i (List.mem_cons_of_mem _ hi))
      (fun i hi => hp i (List.mem_cons_of_mem _ hi))
    have h := S.weight_bound f z (hr z List.mem_cons_self)
    rw [List.map_cons,List.sum_cons]
    unfold attachments vectors at *
    cases he : tag z with
    | ordinary =>
      rw [hl z List.mem_cons_self he,Nat.cast_zero,zero_pow (by decide : 4 ≠ 0),mul_zero] at h
      simpa only [List.filter_cons,he,reduceCtorEq,decide_false,Bool.false_eq_true,↓reduceIte,
        zero_add] using add_le_add h ht
    | vector =>
      simp only [List.filter_cons,he,reduceCtorEq,decide_false,Bool.false_eq_true,↓reduceIte,
        decide_true,List.map_cons,List.sum_cons,mul_add]
      exact (add_le_add h ht).trans_eq (add_left_comm _ _ _)
    | preliminary =>
      have h0 := S.preliminary_bound f z (hr z List.mem_cons_self)
        (hp z List.mem_cons_self he)
      simp only [List.filter_cons,he,reduceCtorEq,decide_false,Bool.false_eq_true,↓reduceIte,
        decide_true,List.map_cons,List.sum_cons]
      exact (add_le_add h0 ht).trans_eq (add_assoc _ _ _).symm

end GI.Tasks.Branch.Series
