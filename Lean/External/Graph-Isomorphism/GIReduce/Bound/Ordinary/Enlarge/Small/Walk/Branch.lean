module

public import GIReduce.Bound.Ordinary.Enlarge.Small.Walk.Iterate
public import GIReduce.Bound.Ordinary.Linked.Transport

@[expose] public section

/-!
# Testing one prescribed root image

The row transporter shifts the target of the walk. A successful
walk is translated back to a coset in the original cover.
-/

namespace GI.Faithful.Linked.Input.Turns

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] {d m s k n l : ℕ}
    {t : Input d m s k n G Q} {A : Parts t.S.rows (Fin l)}
    {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates}
    {T : Tables.Reduction r d} {p : Monomial} (R : t.Turns A F c T p)
    (i v : Fin k) (f : ∀ y : F.Request c, y.val.Reply)

def callBranch : Query (fun y : F.Request c => y.val.Reply) (Answer G) :=
  .charge (t.width^(8+r.operation)) <|
    match t.transporter i v with
    | none => .done none
    | some z =>
      (R.walk i (fun x => t.target (t.S.points.act x z.rep)) k).bind fun w =>
        .done (t.translate i z.rep w)

theorem branch_short : Tables.Compact m ((R.callBranch i v).run f) := by
  simp only [callBranch, Query.run]
  split
  · exact fun _ h => by contradiction
  rw [Query.run_bind, Query.run]
  exact t.translate_short _ _ (R.walk_short i _ k f (Fin.pos i).ne')

theorem branch_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ (R.callBranch i v).requests f, y.val.Good (f y)) :
    values ((R.callBranch i v).run f) = A.branch t.S i t.source t.target v := by
  simp only [callBranch, Query.run, Query.requests] at hf ⊢
  cases hn : t.transporter i v with
  | none =>
    have he := Tables.transporter_exact t.coverNumbered t.S.labels i v
    rw [← transporter, hn] at he
    symm
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro g h
    exact he.ge h.1
  | some z =>
    rw [hn, Query.requests_bind, Query.requests, List.append_nil] at hf
    have h := R.walk_exact i (fun x => t.target (t.S.points.act x z.rep)) k f ht hp hf
    ext g
    rw [Query.run_bind, Query.run, values, translate, Matching.Problem.mem_translate,
      projected_solutions, ← values, h, A.branch_image _ _ _ _ _ (t.moves i v hn), Fintype.card_fin]
    rfl

theorem branch_priced (hd : 5 ≤ d) (hp : T.Priced) :
    (R.callBranch i v).localCost f ≤ (branchWork r p).eval (Scales.mk d).F j.measure ∧
    ((R.callBranch i v).requests f).length ≤ (walkCalls r p).eval (Scales.mk d).P j.measure := by
  have h := Monomial.plus_eval (Perfect.raise p.asWork (8+r.operation)) (walkWork r p)
    (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure)
  rw [Perfect.raise_eval] at h
  have hw := Nat.pow_le_pow_left (R.width.trans (p.work_eval (sc := Scales.mk d)
    ((by decide : 2 ≤ 5).trans hd) _)) (8+r.operation)
  simp only [callBranch, Query.localCost, Query.requests]
  split
  · exact ⟨(Nat.add_le_add hw (Nat.zero_le _)).trans h, Nat.zero_le _⟩
  rename_i z _
  obtain ⟨ha, hb⟩ := R.walk_priced i (fun x => t.target (t.S.points.act x z.rep)) f hd hp
  simp only [Query.localCost_bind, Query.localCost, Query.requests_bind, Query.requests,
    Nat.add_zero, List.append_nil]
  exact ⟨(Nat.add_le_add hw ha).trans h, hb⟩

end GI.Faithful.Linked.Input.Turns
