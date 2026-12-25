module

public import GIReduce.Bound.Ordinary.Enlarge.Ticket

@[expose] public section

/-!
# Bilateral restoration of an expanded intersection

The second request uses the projected first answer. The proof
uses correctness only at the labels reached by this dialogue.
The fee is the allowance for one projection and pullback.
-/

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} {x : Presented d m s k n G Q}
    (A B : x.Side)

variable (fee : ℕ)

def finish : Answer (A.Pairs B) → Query (fun q : A.Ticket B => q.Reply) (Answer (A.Pairs B))
  | none => .done none
  | some z => .charge fee (.ask (.second z) fun r => .done ((Ticket.second z).restore r))

def restore : Answer (A.Pairs B) → Query (fun q : A.Ticket B => q.Reply) (Answer (A.Pairs B))
  | none => .done none
  | some z => .charge fee (.ask (.first z) fun r =>
      A.finish B fee ((Ticket.first z).restore r))

variable (start : Answer (A.Pairs B)) (f : ∀ q : A.Ticket B, q.Reply)

theorem finish_exact
    (hf : ∀ q ∈ (A.finish B fee start).requests f, q.job.Good (f q)) :
    values ((A.finish B fee start).run f) = values start ∩ A.oldRight B := by
  cases start with
  | none => exact (Set.empty_inter _).symm
  | some z =>
    exact B.E.pull_exact (A.pairNumbered B) (A.right B) z (hf (.second z) (by simp [finish,
      Query.requests]))

theorem restore_exact
    (hf : ∀ q ∈ (A.restore B fee start).requests f, q.job.Good (f q)) :
    values ((A.restore B fee start).run f) = values start ∩ A.oldLeft B ∩ A.oldRight B := by
  cases start with
  | none =>
    change (∅ : Set (A.Pairs B)) = ∅ ∩ _ ∩ _
    rw [Set.empty_inter,Set.empty_inter]
  | some z =>
    simp only [restore,Query.requests,List.mem_cons] at hf
    simp only [restore,Query.run]
    rw [A.finish_exact B fee _ f (fun q h => hf _ (.inr h))]
    exact congrArg (fun w => w ∩ A.oldRight B)
      (A.E.pull_exact (A.pairNumbered B) (A.left B) z (hf (.first z) (.inl rfl)))

theorem finish_short : Tables.Compact ((s+n)+(s+n)) ((A.finish B fee start).run f) := by
  cases start with
  | none => exact fun _ e => by contradiction
  | some z => exact (Ticket.second z).short _

theorem restore_short : Tables.Compact ((s+n)+(s+n)) ((A.restore B fee start).run f) := by
  cases start with
  | none => exact fun _ e => by contradiction
  | some z => exact A.finish_short B fee _ f

theorem finish_price :
    (A.finish B fee start).localCost f ≤ fee ∧ ((A.finish B fee start).requests f).length ≤ 1 := by
  cases start <;> simp [finish,Query.localCost,Query.requests]

theorem restore_price :
    (A.restore B fee start).localCost f ≤ 2*fee ∧
      ((A.restore B fee start).requests f).length ≤ 2 := by
  cases start with
  | none => simp [restore,Query.localCost,Query.requests]
  | some z =>
    simp only [restore,Query.localCost,Query.requests,List.length_cons,two_mul]
    obtain ⟨h,c⟩ := A.finish_price B fee ((Ticket.first z).restore (f (.first z))) f
    exact ⟨Nat.add_le_add_left h _,Nat.succ_le_succ c⟩

end GI.Faithful.Linked.Presented.Side
