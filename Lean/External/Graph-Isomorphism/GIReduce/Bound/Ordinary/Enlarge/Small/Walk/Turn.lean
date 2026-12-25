module

public import GIReduce.Bound.Ordinary.Enlarge.Small.Walk.Turns
public import GIReduce.Bound.Ordinary.Linked.WalkPrice

@[expose] public section

/-!
# Updating a rooted answer after a screened comparison

The comparison sees the previous coset and the shifted target.
An empty answer persists. A failed screen is unreachable from a
correct answer of bounded length.
-/

namespace GI.Faithful.Linked.Input.Turns

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] {d m s k n l : ℕ}
    {t : Input d m s k n G Q} {A : Parts t.S.rows (Fin l)}
    {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates}
    {T : Tables.Reduction r d} {p : Monomial} (R : t.Turns A F c T p)
    (i : Fin k) (b : Fin n → Bool) (u : ℕ) (f : ∀ y : F.Request c, y.val.Reply)

def turn (v : Answer (t.S.isotropy i)) :
    Query (fun y : F.Request c => y.val.Reply) (Answer (t.S.isotropy i)) :=
  .charge (t.width^(14+r.operation)) <|
    match v with
    | none => .done none
    | some z =>
      if h : t.screen A i u z = true then
        (R.run i u b z h).bind fun y => .done (t.update i z y)
      else .done none

theorem turn_short (v : Answer (t.S.isotropy i)) :
    Tables.Compact m ((R.turn i b u v).run f) := by
  simp only [turn, Query.run]
  split
  · exact fun _ h => by contradiction
  split
  · rename_i z h
    rw [Query.run_bind, Query.run]
    exact t.update_short _ _ (R.short i u b z h f)
  exact fun _ h => by contradiction

theorem turn_exact (ht : T.Correct) (hp : T.Priced) (v : Answer (t.S.isotropy i))
    (hs : ∀ z, v = some z → z.generators.length ≤ t.width^3)
    (hv : values v = A.rooted t.S i u t.source b)
    (hf : ∀ y ∈ (R.turn i b u v).requests f, y.val.Good (f y)) :
    values ((R.turn i b u v).run f) = A.rooted t.S i (u+1) t.source b := by
  cases v with
  | none =>
    have he := A.next_le t.S i u t.source b
    rw [← hv] at he
    exact Set.Subset.antisymm (Set.empty_subset _) he
  | some z =>
    have h := t.screen_of_exact A i u z hv (hs z rfl)
    simp only [turn, dite_eq_left h, Query.run, Query.run_bind, Query.requests,
      Query.requests_bind, List.append_nil] at hf ⊢
    exact t.update_exact A i u b z R.bounded hv _ (R.exact i u b z h f ht hp hv hf)

include R in
theorem turn_charge (hd : 5 ≤ d) :
    t.width^(14+r.operation) + (totalWork r (cube p)).eval (Scales.mk d).F j.measure ≤
      (roundWork r p).eval (Scales.mk d).F j.measure := by
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  rw [Perfect.raise_eval]
  exact Nat.add_le_add_right (Nat.pow_le_pow_left (R.width.trans (p.work_eval
    (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)) _) _

theorem turn_priced (hd : 5 ≤ d) (hp : T.Priced) (v : Answer (t.S.isotropy i)) :
    (R.turn i b u v).localCost f ≤ (roundWork r p).eval (Scales.mk d).F j.measure ∧
    ((R.turn i b u v).requests f).length ≤
      (totalCalls r (cube p)).eval (Scales.mk d).P j.measure := by
  have hw := R.turn_charge hd
  simp only [turn, Query.localCost, Query.requests]
  split
  · exact ⟨(Nat.add_le_add_left (Nat.zero_le _) _).trans hw, Nat.zero_le _⟩
  split
  · rename_i z h
    obtain ⟨ha, hb⟩ := R.priced i u b z h f hd hp
    simp only [Query.localCost_bind, Query.localCost, Nat.add_zero,
      Query.requests_bind, Query.requests, List.append_nil]
    exact ⟨(Nat.add_le_add_left ha _).trans hw, hb⟩
  exact ⟨(Nat.add_le_add_left (Nat.zero_le _) _).trans hw, Nat.zero_le _⟩

end GI.Faithful.Linked.Input.Turns
