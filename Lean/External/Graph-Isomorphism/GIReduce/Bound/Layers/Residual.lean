module

public import GIReduce.Bound.Layers.Barrier
public import GIReduce.Bound.Layers.Ledger

@[expose] public section

/-!
# Reducing ordinary projections to a supplied large normal layer

At most one residual request occurs. Its log-index exponent is
unchanged, its cyclic list is empty, and its additional normal list
uses at most the fifth power of the request bound in bits.
-/

namespace GI.Faithful

open GI.Bound GI.Faithful.Layer

variable {d k e N : ℕ} {a : Monomial}

structure LargeProjection (d k : ℕ) where
  run (N : ℕ) (t : TopQuestion d) : BeyondPowers k N t → t.J.cyclicLifts = [] →
    Barrier t.J (projectedCap d N) → t.Reply × ℕ

namespace LargeProjection

variable (A : LargeProjection d k) (t : TopQuestion d) (h : BeyondPowers k N t)
    (he : t.J.cyclicLifts = [])

def Correct : Prop :=
  ∀ n (x : TopQuestion d) h he w, x.Good (A.run n x h he w).1

def Priced (p : Monomial) : Prop :=
  ∀ n x h he w, (A.run n x h he w).2 ≤ p.eval (Scales.mk d).F n

include h in
theorem extra_bits (w : Barrier t.J (projectedCap d N)) : w.upper.generatorBits.length ≤ N^5 := by
  have hd := t.degree_le.trans h.1.1.1.1
  exact w.upper.generators_size (by omega) (by omega)

def ask : (t.reduced N).Reply × ℕ :=
  match hf : (t.reduced N).tryTerminal (N^26) with
  | some r => (r,0)
  | none => A.run (N^26) (t.reduced N) (t.reduced_failed h he hf).1
      t.reduced_empty (t.barrier h he hf)

theorem ask_good (ha : A.Correct) : (t.reduced N).Good (A.ask t h he).1 := by
  unfold ask
  split
  · exact (t.reduced N).tryTerminal_good ‹_›
  exact ha _ _ _ _ _

theorem ask_price (ha : A.Priced a) :
    (A.ask t h he).2 ≤ (a.substitute ⟨0,26⟩).eval (Scales.mk d).F N := by
  rw [Monomial.substitute_eval,show (Monomial.mk 0 26).eval (Scales.mk d).F N = N ^ 26 by
    simp [Monomial.eval]]
  unfold ask
  split
  · exact Nat.zero_le _
  exact ha _ _ _ _ _

variable (ha : A.Correct)

def extend (e : ℕ) : OrdinaryProjection d k where
  run n x hb hh :=
    let z := A.ask x hb hh
    let hz := (A.ask_good x hb hh ha).1
    (x.finishPairs (x.unwind (x.route n) hz).data,z.2 + Layer.fee x hz e)

theorem correct : (A.extend ha e).Correct := fun n x hb hh =>
  x.unwind_good (x.route n) (A.ask_good x hb hh ha).1

def price (e : ℕ) (p : Monomial) := (p.substitute ⟨0,26⟩).plus (Layer.charge e)

theorem priced (hp : A.Priced a) : (A.extend ha e).Priced (price e a) := by
  intro n x hb hh
  have hn := (by decide : 2 ≤ 16).trans (x.min_measure.trans hb.1.1.1.1)
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos hn)
  exact Nat.add_le_add (A.ask_price x hb hh hp) (Layer.priced x _ hb hh)

end LargeProjection
end GI.Faithful
