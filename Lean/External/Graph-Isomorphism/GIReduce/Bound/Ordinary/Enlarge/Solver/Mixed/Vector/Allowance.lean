module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Ledger

@[expose] public section

/-!
# Fourth-power allowance for an adaptive homogeneous reduction

Apply the split inequality to the actual vector rows. Apply the
single-family inequality with one slot to the optional attachment.
No assumption about response correctness enters the estimate.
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

variable {S f} {b : ℕ} {tag : I → Kind} {l : List I}

namespace SplitLedger

variable (h : S.SplitLedger f tag l b)
include h

theorem one :
    ((attachments tag l).map (fun z => (S.mass z:ℝ)^4)).sum ≤ B.mass x ^ 4 := by
  apply fourth_family (b := 1) _ (fun z => (S.mass z:ℝ)) (by decide)
    (by simpa using h.single)
  intro z hz
  obtain ⟨hm,ht⟩ := List.mem_filter.mp hz
  exact ⟨Nat.cast_nonneg _,by simpa using h.main z hm (of_decide_eq_true ht)⟩

theorem many :
    4 * ((vectors tag l).map (fun z => (S.mass z:ℝ)^4)).sum ≤ B.mass x ^ 4 := by
  apply fourth_split _ (fun z => (S.mass z:ℝ)) h.two h.count
  intro z hz
  obtain ⟨hm,ht⟩ := List.mem_filter.mp hz
  exact ⟨Nat.cast_nonneg _,h.split z hm (of_decide_eq_true ht)⟩

theorem allowance (hk : (B.label x).kind = .vector) (hr : ∀ z ∈ l, S.guard z) :
    B.Allowance x (l.flatMap (fun z => (S.part z).visits f)) := by
  rw [Branch.Allowance,ite_eq_left hk,S.total_weight]
  apply (S.weighted_rows f tag l hr h.small h.kind).trans
  apply (add_le_add h.one h.many).trans
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end SplitLedger

end GI.Tasks.Branch.Series
