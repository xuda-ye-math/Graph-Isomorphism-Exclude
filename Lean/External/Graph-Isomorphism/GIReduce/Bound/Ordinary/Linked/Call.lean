module

public import GIReduce.Bound.Ordinary.Linked.Translate

@[expose] public section

/-!
# Sending a local row comparison

Use the matching reduction on the point action supported on one
fiber. Its question sizes are independent of the number of other
fibers and of the number of candidate row images.
-/

namespace GI.Faithful.Linked.Input

open GI.Bound GI.Faithful.Ordinary

def cube (p : Monomial) := (Monomial.mk 0 3).substitute p

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (t : Input d m s k n G Q)
    {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}

structure Ready (F : Frame j) (c : Rules) (r : Tables.Rates) (p : Monomial) :
    Prop extends t.Limits F c r p where
  more : Matching.Support c r (cube p) j
  bounded : GammaHat d t.S.points.toPerm.range
  localTop : ∀ i, Nat.clog 2 (Nat.card (t.S.focused i).toPerm.range) ≤
    F.scale * c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure+1)
  localIndex : F.topLog = 0 → ∀ i, Nat.clog 2 (Nat.card (t.S.focused i).toPerm.range) ≤
    (d+2+Nat.clog 2 j.measure)^c.index

variable (T : Tables.Reduction r d) (H : t.Ready F c r p) (i j' : Fin k)

theorem localSize (z : G) :
    (t.entryProblem i H.bounded z).width ≤ (cube p).eval (Scales.mk d).P j.measure := by
  rw [cube,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  exact (t.local_width _ _ _).trans (Nat.pow_le_pow_left H.width _)

theorem admissible (z : G) :
    let R := t.entryProblem i H.bounded z
    Ordinary.Table.Limits F c r R.numbered R.table :=
  Matching.general_limits _ H.more (t.localSize H i z)
    ((t.local_log _ _ _).trans (H.localTop i))
    (fun h => (t.local_log _ _ _).trans (H.localIndex h i))

variable [DecidableEq G]

def send : Query (fun u : F.Request c => u.val.Reply) (Answer G) :=
  .charge (t.width^(8+r.operation)) <|
    match t.transporter i j' with
    | none => .done none
    | some u =>
      ((t.entryProblem i H.bounded u.rep).run T (t.admissible H i u.rep)).bind fun v =>
        .done (t.translate i u.rep v)

variable (f : ∀ u : F.Request c, u.val.Reply)

theorem send_short : Tables.Compact m ((t.send T H i j').run f) := by
  simp only [send,Query.run]
  split
  · exact fun _ h => by contradiction
  rename_i u _
  rw [Query.run_bind,Query.run]
  exact t.translate_short _ _ (fun _ h =>
    (t.entryProblem i H.bounded u.rep).short T (t.admissible H i u.rep) f h)

theorem send_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ u ∈ (t.send T H i j').requests f, u.val.Good (f u)) :
    values ((t.send T H i j').run f) = t.cell i j' := by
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
  exact ((t.entryProblem i H.bounded u.rep).correct T (t.admissible H i u.rep) f ht hp
    (t.local_uniform _ _ _) hf g).trans (and_iff_right (t.whole i H.bounded u.rep g))

end GI.Faithful.Linked.Input
