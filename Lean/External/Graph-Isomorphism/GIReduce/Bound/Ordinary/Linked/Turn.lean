module

public import GIReduce.Bound.Ordinary.Linked.Routing

@[expose] public section

/-!
# A single adaptive comparison of the expanded ball

The previous coset supplies the subgroup and target shift. A failed
membership check ends the branch. An empty answer also persists
because the set of constraints can only grow.
-/

namespace GI.Faithful.Linked.Input

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] [DecidableEq G]
    {d m s k n l a : ℕ} (t : Input d m s k n G Q)
    (A : Parts t.S.rows (Fin l)) {j : Internal d} {F : Frame j}
    {c : Rules} {r : Tables.Rates} {p : Monomial}
    (T : Tables.Reduction r d) (R : t.Routed A F c r p a)
    (i : Fin k) (b : Fin n → Bool) (u : ℕ)
    (f : ∀ y : F.Request c, y.val.Reply)

def turn (v : Answer (t.S.isotropy i)) :
    Query (fun y : F.Request c => y.val.Reply) (Answer (t.S.isotropy i)) :=
  .charge (t.width^(14+r.operation)) <|
    match v with
    | none => .done none
    | some z =>
      if h : t.screen A i u z = true then
        ((t.stageProblem A i u b z R.bounded).independent T
          (t.stage_ready A R i u b z h)).bind fun y => .done (t.update i z y)
      else .done none

theorem turn_short (v : Answer (t.S.isotropy i)) :
    Tables.Compact m ((t.turn A T R i b u v).run f) := by
  simp only [turn,Query.run]
  split
  · exact fun _ h => by contradiction
  split
  · rw [Query.run_bind,Query.run]
    exact t.update_short _ _ (independent_short _ _ _ _)
  exact fun _ h => by contradiction

theorem turn_exact (ht : T.Correct) (hp : T.Priced) (v : Answer (t.S.isotropy i))
    (hs : ∀ z, v = some z → z.generators.length ≤ t.width^3)
    (hv : values v = A.rooted t.S i u t.source b)
    (hf : ∀ y ∈ (t.turn A T R i b u v).requests f, y.val.Good (f y)) :
    values ((t.turn A T R i b u v).run f) = A.rooted t.S i (u+1) t.source b := by
  cases v with
  | none =>
    have he := A.next_le t.S i u t.source b
    rw [← hv] at he
    exact Set.Subset.antisymm (Set.empty_subset _) he
  | some z =>
    have h := t.screen_of_exact A i u z hv (hs z rfl)
    simp only [turn,dite_eq_left h,Query.run,Query.run_bind,Query.requests,
      Query.requests_bind,List.append_nil] at hf ⊢
    exact t.update_exact A i u b z R.bounded hv _
      (independent_correct _ _ _ _ ht hp (t.stage_independent A R i u b z hv) hf)

end GI.Faithful.Linked.Input
