module

public import GIReduce.Bound.Height.Joined.Ticket

@[expose] public section

/-!
# Restoring both sides of the supported intersection

The second projection is taken on the pulled-back first answer.
It remains in the second expansion because the first pullback
retains the original pair. Empty intersections stop immediately.
-/

noncomputable section

namespace GI.Faithful.Linked.Presented.Side.Join

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {A B : x.Side} {Φ : ℝ} (J : A.Join B Φ)

abbrev Tree := Query (fun t : J.Ticket => t.Reply)

abbrev Answers := ∀ t : J.Ticket, t.Reply

variable (fee : ℕ)

def finish : Answer (A.Product B) → J.Tree (Answer (A.Product B))
  | none => .done none
  | some z => .charge fee (.ask (.second z) fun r =>
    .done ((Ticket.second (J := J) z).restore r))

def restore : Answer (A.Product B) → J.Tree (Answer (A.Product B))
  | none => .done none
  | some z => .charge fee (.ask (.first z) fun r =>
    J.finish fee ((Ticket.first (J := J) z).restore r))

variable (start : Answer (A.Product B)) (f : J.Answers)

theorem finish_exact
    (hz : ∀ p ∈ values start, p.2 ∈ J.second.schedule.expanded)
    (hf : ∀ t ∈ (J.finish fee start).requests f, t.job.Good (f t)) :
    values ((J.finish fee start).run f) = values start ∩ A.secondRange B := by
  cases start with
  | none => exact (Set.empty_inter _).symm
  | some z =>
    exact J.second.pull_exact (A.covers B)
      (MonoidHom.snd A.projection.hull B.projection.hull) z (fun _ h => hz _ h)
      (hf (.second z) List.mem_cons_self)

theorem first_exact (u : Perm n) (z : GeneratorCoset (A.Product B))
    (hz : z.solutions = J.expanded u) (hf : (Ticket.first (J := J) z).job.Good (f (.first z))) :
    values ((Ticket.first (J := J) z).restore (f (.first z))) =
      J.expanded u ∩ A.firstRange B := by
  rw [← hz]
  exact J.first.pull_exact (A.covers B)
    (MonoidHom.fst A.projection.hull B.projection.hull) z
    (fun _ h => (show _ ∈ J.expanded u from hz ▸ h).1) hf

theorem restore_exact (u : Perm n) (hs : values start = J.expanded u)
    (hf : ∀ t ∈ (J.restore fee start).requests f, t.job.Good (f t)) :
    values ((J.restore fee start).run f) = A.correlated B u := by
  rw [← J.exact_set]
  cases start with
  | none =>
    rw [← hs]
    change (∅ : Set (A.Product B)) = ∅ ∩ _ ∩ _
    rw [Set.empty_inter,Set.empty_inter]
  | some z =>
    simp only [restore,Query.requests,List.mem_cons] at hf
    have he := J.first_exact f u z hs (hf (.first z) (.inl rfl))
    have h₂ := J.finish_exact fee ((Ticket.first (J := J) z).restore (f (.first z))) f
      (by rw [he]; exact fun _ h => h.1.2.1) (fun _ h => hf _ (.inr h))
    rw [he] at h₂
    exact h₂

theorem finish_short : Tables.Compact ((s+n)+(s+n)) ((J.finish fee start).run f) := by
  cases start with
  | none => exact fun _ e => by contradiction
  | some z => exact (Ticket.second (J := J) z).short _

theorem restore_short : Tables.Compact ((s+n)+(s+n)) ((J.restore fee start).run f) := by
  cases start with
  | none => exact fun _ e => by contradiction
  | some z => exact J.finish_short fee _ f

theorem finish_price :
    (J.finish fee start).localCost f ≤ fee ∧ ((J.finish fee start).requests f).length ≤ 1 := by
  cases start <;> simp [finish,Query.localCost,Query.requests]

theorem restore_price :
    (J.restore fee start).localCost f ≤ 2*fee ∧
      ((J.restore fee start).requests f).length ≤ 2 := by
  cases start with
  | none => simp [restore,Query.localCost,Query.requests]
  | some z =>
    simp only [restore,Query.localCost,Query.requests,List.length_cons,two_mul]
    obtain ⟨h,c⟩ := J.finish_price fee ((Ticket.first (J := J) z).restore (f (.first z))) f
    exact ⟨Nat.add_le_add_left h _,Nat.succ_le_succ c⟩

end GI.Faithful.Linked.Presented.Side.Join
