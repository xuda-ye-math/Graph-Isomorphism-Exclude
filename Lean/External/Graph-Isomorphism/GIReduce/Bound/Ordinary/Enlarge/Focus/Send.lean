module

public import GIReduce.Bound.Ordinary.Enlarge.Focus.Limits

@[expose] public section

/-!
# Solving one marked comparison

The transporter specifies both images. Restrict the resulting
matching problem to the stabilizer, send its split table, and
translate the answer back into the covering group.
-/

namespace GI.Faithful.Linked.Input.Probe

open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

variable {G Q B : Type} [Group G] [Group Q] {d m s k n a : ℕ} {t : Input d m s k n G Q}
    {i : Fin k} (D : t.Probe i a B)

variable {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}
    (T : Tables.Reduction r d) (H : MovingRows.Ready t F c r p a B)

variable [DecidableEq G] (j' : Fin k)

def send : Query (fun u : F.Request c => u.val.Reply) (Answer G) :=
  .charge (t.width^(8+r.operation)) <|
    match t.transporter i j' with
    | none => .done none
    | some u =>
      ((D.problem u.rep).runLocal T (D.local_limits H u.rep)).bind fun v =>
        .done (t.translate i u.rep v)

variable (f : ∀ u : F.Request c, u.val.Reply)

theorem send_short : Tables.Compact m ((D.send T H j').run f) := by
  simp only [send,Query.run]
  split
  · exact fun _ h => by contradiction
  rename_i u _
  rw [Query.run_bind,Query.run]
  exact t.translate_short _ _ (fun _ h =>
    (D.problem u.rep).shortLocal T (D.local_limits H u.rep) f h)

theorem send_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ u ∈ (D.send T H j').requests f, u.val.Good (f u)) :
    values ((D.send T H j').run f) = t.cell i j' := by
  simp only [send,Query.run,Query.requests] at hf ⊢
  split
  · rename_i he
    exact (t.missing i j' he).symm
  rename_i u he
  rw [he] at hf
  simp only [Query.requests_bind,Query.requests,List.append_nil] at hf
  rw [Query.run_bind,Query.run]
  apply t.translate_exact _ _ _ (t.moves _ _ he)
  intro g
  exact ((D.problem u.rep).correctLocal T (D.local_limits H u.rep) f ht hp
    (D.uniform _) hf g).trans (and_iff_right (D.whole u.rep g))

theorem send_priced (hd : 5 ≤ d) (hp : T.Priced) :
    (D.send T H j').localCost f ≤ (entryWork r p).eval (Scales.mk d).F j.measure ∧
    ((D.send T H j').requests f).length ≤
      (Matching.calls r (cube p)).eval (Scales.mk d).P j.measure := by
  simp only [send,Query.localCost,Query.requests]
  have h := Monomial.plus_eval (Perfect.raise p.asWork (8+r.operation)) (Matching.work r (cube p))
    (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure)
  rw [Perfect.raise_eval] at h
  have hw := Nat.pow_le_pow_left (H.width.trans (p.work_eval (sc := Scales.mk d)
    ((by decide : 2 ≤ 5).trans hd) _)) (8+r.operation)
  split
  · exact ⟨(Nat.add_le_add hw (Nat.zero_le _)).trans h,Nat.zero_le _⟩
  rename_i u _
  obtain ⟨ha,hb⟩ := Matching.costLocal _ T (D.local_limits H u.rep) f hd hp
    (D.local_width H u.rep)
  simp only [Query.localCost_bind,Query.localCost,Query.requests_bind,Query.requests,
    Nat.add_zero,List.append_nil]
  exact ⟨(Nat.add_le_add hw ha).trans h,hb⟩

end GI.Faithful.Linked.Input.Probe
