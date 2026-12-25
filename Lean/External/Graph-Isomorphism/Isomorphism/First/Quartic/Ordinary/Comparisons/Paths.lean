module

public import GIReduce.Bound.Ordinary.Enlarge.Restore
public import GIReduce.Bound.Height.Joined.Answer

@[expose] public section

/-!
# The adaptive restoration log

Both types of restoration request use the first answer to compute the
second projection. The two option operations describe all three paths,
including the branch with exactly one restoration.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.Faithful
open GI.Faithful.Linked

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side)
    (fee : ℕ) (z : Answer (A.Pairs B)) (f : ∀ i : A.Ticket B, i.Reply)

namespace Early

open GI.Faithful.Linked.Presented.Side

def first := z.bind (fun u => (Ticket.first u).restore (f (.first u)))

theorem requests :
    ((A.restore B fee z).requests f) =
      (z.map Ticket.first).toList ++ ((first A B z f).map Ticket.second).toList := by
  cases z with
  | none => rfl
  | some u =>
    change Ticket.first u :: (A.finish B fee (first A B (some u) f)).requests f =
      Ticket.first u :: ((first A B (some u) f).map Ticket.second).toList
    cases first A B (some u) f <;> rfl

theorem result :
    ((A.restore B fee z).run f) =
      (first A B z f).bind (fun u => (Ticket.second u).restore (f (.second u))) := by
  cases z with
  | none => rfl
  | some u =>
    change (A.finish B fee (first A B (some u) f)).run f = _
    cases first A B (some u) f <;> rfl

end Early

namespace Late

open GI.Faithful.Linked.Presented.Side.Join

variable [Finite G] {A B} {Φ : ℝ} (J : A.Join B Φ) (r : Answer (A.Product B)) (h : J.Answers)

def first := r.bind (fun u => (Ticket.first u).restore (h (.first u)))

theorem requests :
    ((J.answer fee r).requests h) =
      (r.map Ticket.first).toList ++ ((first J r h).map Ticket.second).toList := by
  rw [J.answer_requests]
  cases r with
  | none => rfl
  | some u =>
    change Ticket.first u :: (J.finish fee (first J (some u) h)).requests h =
      Ticket.first u :: ((first J (some u) h).map Ticket.second).toList
    cases first J (some u) h <;> rfl

theorem result :
    ((J.answer fee r).run h) =
      A.returnPairs B ((first J r h).bind (fun u => (Ticket.second u).restore (h (.second u)))) := by
  rw [J.answer_run]
  cases r with
  | none => rfl
  | some u =>
    change A.returnPairs B ((J.finish fee (first J (some u) h)).run h) = _
    cases first J (some u) h <;> rfl

end Late

end GI.Quartic.OrdinaryRAM.Regular.Comparison
