module

public import GIReduce.Bound.Solvable.Terminal
public import GIReduce.Bound.Layers.Residual

@[expose] public section

/-!
# Projection with no remaining quotient of solvable action

A single external question may be asked. Its packet keeps the same
cover, empty cyclic list and logarithmic index exponent. It is supplied
with a large normal section on which every nonzero equivariant quotient
has nonsolvable conjugation image.
-/

namespace GI.Faithful

open GI.Bound GI.Faithful.Layer

variable {d k e N : ℕ} {a : Monomial}

namespace TopQuestion

variable (t : TopQuestion d) (h : BeyondPowers k N t) (he : t.J.cyclicLifts = [])

include h he in
theorem quotient_small : SmallIndex k (N^26) (t.quotientTask N) :=
  t.segment_small _ _ h.1.1.1 he

theorem quotient_empty (N : ℕ) : (t.quotientTask N).J.cyclicLifts = [] := rfl

variable (hf : (t.quotientTask N).tryTerminal (N^26) = none)

include h he hf in
theorem quotient_failed : BeyondPowers k (N^26) (t.quotientTask N) :=
  (t.quotientTask N).tryTerminal_failed hf (t.quotient_small h he)
    (t.quotient_empty N) h.1.1.2.2

def actionBarrier :
    {w : Barrier (t.quotientTask N).J (projectedCap d (N^26)) // w.NoSolvable} :=
  (t.chain N).barrier (t.chain N).ascending (by
    intro ht
    have hu : (t.quotientTask N).J.order = 1 := by
      rw [TopBase.order_eq]
      change Nat.card (t.J.cover.group ⧸ (t.chain N).last.group) = 1
      rw [← Subgroup.index_eq_card,ht,Subgroup.index_top]
    have hl := (t.quotient_failed h he hf).1.2.1
    have hm := Layer.min t h.1.1.1.1
    unfold allowance at hm
    omega)

include h hf in
theorem failed_nonsolvable : ¬ Group.IsSolvable t.J.cover.denote := by
  intro hs
  rw [t.solvable_listed h.1.1.1.1 hs] at hf
  contradiction

end TopQuestion

structure SolvableProjection (d k : ℕ) where
  run (N : ℕ) (t : TopQuestion d) : BeyondPowers k N t → t.J.cyclicLifts = [] →
    (w : Barrier t.J (projectedCap d N)) → w.NoSolvable → t.Reply × ℕ

namespace SolvableProjection

variable (A : SolvableProjection d k) (t : TopQuestion d) (h : BeyondPowers k N t)
    (he : t.J.cyclicLifts = [])

def Correct : Prop :=
  ∀ n (x : TopQuestion d) h he w hw, x.Good (A.run n x h he w hw).1

def Priced (p : Monomial) : Prop :=
  ∀ n x h he w hw, (A.run n x h he w hw).2 ≤ p.eval (Scales.mk d).F n

def ask : (t.quotientTask N).Reply × ℕ :=
  match hf : (t.quotientTask N).tryTerminal (N^26) with
  | some r => (r,0)
  | none =>
    let z := t.actionBarrier h he hf
    A.run (N^26) (t.quotientTask N) (t.quotient_failed h he hf) (t.quotient_empty N)
      z.val z.property

theorem ask_good (ha : A.Correct) : (t.quotientTask N).Good (A.ask t h he).1 := by
  unfold ask
  split
  · exact (t.quotientTask N).tryTerminal_good ‹_›
  exact ha _ _ _ _ _ _

theorem ask_price (ha : A.Priced a) :
    (A.ask t h he).2 ≤ (a.substitute ⟨0,26⟩).eval (Scales.mk d).F N := by
  rw [Monomial.substitute_eval,show (Monomial.mk 0 26).eval (Scales.mk d).F N = N ^ 26 by
    simp [Monomial.eval]]
  unfold ask
  split
  · exact Nat.zero_le _
  exact ha _ _ _ _ _ _

variable (ha : A.Correct)

def extend (e : ℕ) : OrdinaryProjection d k where
  run _ x hb hh :=
    let z := A.ask x hb hh
    let hz := (A.ask_good x hb hh ha).1
    (x.finishPairs (x.back hz).result.data,z.2+x.linearFee hz e)

theorem correct : (A.extend ha e).Correct := fun _ x hb hh =>
  x.back_good (A.ask_good x hb hh ha).1

theorem priced (hp : A.Priced a) :
    (A.extend ha e).Priced (LargeProjection.price (TopQuestion.actionRate e) a) := by
  intro n x hb hh
  have hn := (by decide : 2 ≤ 16).trans (x.min_measure.trans hb.1.1.1.1)
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos hn)
  exact Nat.add_le_add (A.ask_price x hb hh hp) (x.linear_price hb.1.1.1.1 _ _)

end SolvableProjection
end GI.Faithful
