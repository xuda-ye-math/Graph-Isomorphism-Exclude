module

public import GIReduce.Bound.Ordinary.Enlarge.Small.Send

@[expose] public section

/-!
# Solving the table of the marked root

After clipping arbitrary replies, verify table compatibility.
The root action is passed to the local factor. The same original
generator lists are used to restore the answer.
-/

namespace GI.Faithful.Linked.Input.Focus

open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

variable {G Q : Type} [Group G] [Group Q] {d m s k n a : ℕ} {t : Input d m s k n G Q}
    (D : t.Focus a)

variable {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}
    (T : Tables.Reduction r d) (H : Ready t F c r p a)

variable (M : Fin k → Fin k → Answer G) (f : ∀ u : F.Request c, u.val.Reply)

def recover : Query (fun u : F.Request c => u.val.Reply) (Answer G) :=
  .charge (t.fee r.operation) <|
    if h : t.passes (clipped M m) = true then
      (Ordinary.Table.Local.run T (D.admissible H _ h)).bind fun z =>
        .done (t.restore (clipped M m) z)
    else .done none

theorem recover_short : Tables.Compact m ((D.recover T H M).run f) := by
  simp only [recover,Query.run]
  split
  · rw [Query.run_bind,Query.run]
    exact t.restore_compact _ _
  exact fun _ h => by contradiction

theorem recover_exact (ht : T.Correct) (hp : T.Priced) (hi : t.S.Independent)
    (hg : t.GoodEntries M) (hs : ShortRows M m)
    (hf : ∀ u ∈ (D.recover T H M).requests f, u.val.Good (f u)) :
    values ((D.recover T H M).run f) = t.solutions := by
  have he := t.passes_of_good M hg
  simp only [recover,clipped_eq M hs,dite_eq_left he,Query.requests,Query.requests_bind,
    List.append_nil] at hf
  simp only [recover,clipped_eq M hs,dite_eq_left he,Query.run,Query.run_bind]
  exact t.restore_exact M hi hg he _
    (Ordinary.Table.Local.correct T (D.admissible H _ he) f ht hp hf)

theorem recover_priced (hd : 5 ≤ d) (hp : T.Priced) :
    (D.recover T H M).localCost f ≤ (Matching.work r p).eval (Scales.mk d).F j.measure ∧
    ((D.recover T H M).requests f).length ≤ (Matching.calls r p).eval (Scales.mk d).P j.measure := by
  have hw := H.width.trans (p.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)
  rw [Matching.work,Matching.calls,Monomial.substitute_eval,Monomial.substitute_eval]
  refine ⟨le_trans ?_ (Monomial.mono_size _ _ hw),le_trans ?_ (Monomial.mono_size _ _ H.width)⟩
  · simp only [recover,Query.localCost]
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos t.minWidth)
    rw [Monomial.substitute_eval]
    simp only [Monomial.eval,pow_zero,one_mul]
    apply Nat.add_le_add (t.fee_bound _)
    split
    · rename_i h
      simp only [Query.localCost_bind,Query.localCost,Nat.add_zero]
      exact (Ordinary.Table.Local.priced T (D.admissible H _ h) f hd hp).1.trans
        (Monomial.mono_size _ _ (t.packet_size _ h))
    exact Nat.zero_le _
  · simp only [recover,Query.requests]
    change _ ≤ ((Ordinary.Table.price r).calls.substitute ⟨0,14⟩).eval _ _
    rw [Monomial.substitute_eval]
    simp only [Monomial.eval,pow_zero,one_mul]
    split
    · rename_i h
      simp only [Query.requests_bind,Query.requests,List.append_nil]
      exact (Ordinary.Table.Local.priced T (D.admissible H _ h) f hd hp).2.1.trans
        (Monomial.mono_size _ _ (t.packet_size _ h))
    exact Nat.zero_le _

end GI.Faithful.Linked.Input.Focus
