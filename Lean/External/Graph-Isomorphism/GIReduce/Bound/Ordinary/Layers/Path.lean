module

public import GIReduce.Bound.Ordinary.Layers.Choice

@[expose] public section

/-!
# Endpoints and lengths of ordinary layer paths

Each continuation crosses a strict normal inclusion, even when the
preceding run made no progress. The ranks of the underlying cover
bound the number of continuations, independently of all replies.
-/

namespace GI.Faithful.Ordinary.Layers

open GI.Faithful.Layer

namespace Path

variable {d cap : ℕ} {J : TopBase d} {T B : Slice J}
  {Next : Slice J → Slice J → Type} {Stop : Slice J → Type}

def last : {B : Slice J} → Path T cap Next Stop B → Slice J
  | _, .done p _ => p.last
  | _, .stop p _ => p.last
  | _, .step _ _ _ next => next.last

def rounds : {B : Slice J} → Path T cap Next Stop B → ℕ
  | _, .done _ _ => 1
  | _, .stop _ _ => 1
  | _, .step _ _ _ next => next.rounds + 1

variable (p : Path T cap Next Stop B)

theorem ascending : B.group ≤ p.last.group := by
  induction p with
  | done a _ | stop a _ => exact a.ascending
  | step a z _ _ ih => exact a.ascending.trans (z.strict.le.trans ih)

theorem contained : p.last.group ≤ T.group := by
  induction p with
  | done a _ | stop a _ => exact a.contained
  | step _ _ _ _ ih => exact ih

theorem rounds_rank : p.rounds + B.rank ≤ J.degree^2 + 1 := by
  induction p with
  | done | stop =>
    rename_i B _ _
    rw [rounds]
    have := B.rank_bound
    omega
  | step a z m next ih =>
    rename_i B
    rw [rounds]
    have := B.rank_mono z.upper (lt_of_le_of_lt a.ascending z.strict)
    omega

theorem rounds_bound : p.rounds ≤ J.degree^2 + 1 :=
  (Nat.le_add_right _ _).trans p.rounds_rank

def obstruction : {B : Slice J} → (p : Path T cap Next Stop B) →
    p.last.group ≠ T.group → Stop p.last
  | _, .done _ he, h => False.elim (h he)
  | _, .stop _ why, _ => why
  | _, .step _ _ _ next, h => next.obstruction h

end Path

variable {d : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d} {c : Rules}
    {B : Slice (j.single hd).J}

abbrev start (F : Frame j) (hd : 5 ≤ d) (c : Rules) :=
  Chain.build F hd c (Slice.start (j.single hd).J) le_rfl F.full

theorem round_bound (P : Chain F hd c B) : P.rounds ≤ j.measure^3 := by
  apply P.rounds_bound.trans
  have hm := (by decide : 2 ≤ 16).trans j.min_measure
  exact GI.Tables.Size.plus hm (Nat.pow_le_pow_left j.degree_le_measure 2)
    (GI.Tables.Size.one (by omega : 1 ≤ j.measure))

end GI.Faithful.Ordinary.Layers
