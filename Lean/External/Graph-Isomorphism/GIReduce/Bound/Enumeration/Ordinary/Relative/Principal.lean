module

public import GIReduce.Bound.Enumeration.Ordinary.Relative.Price
public import GIReduce.Bound.Enumeration.Ordinary.Uniform

@[expose] public section

/-!
# Principal affine transport on a common cover

Each homogeneous pair uses one visible coordinate table, and the
final grid adds a single table. The denominator check precedes every
grid submission, including replies on invalid continuations.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Terminal.Principal.Enumeration

open GI.Faithful GI.Faithful.Ordinary.TopPrincipal GI.Bound GI.Tables GI.Enumeration
open GI.Vector.Affine.Frame.Coordinate

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {L : Type} [Group L] {M N : Affine.Frame.{0,0} p P d} {μ : N.G →* L}
    {r : Rates} {wt ct : Monomial}

set_option exponentiation.threshold 512 in
theorem fee_bound (hd : 5 ≤ d) (hz : M.Bounds n) (D : Affine.Frame.Chief.Descent M) :
    feeFor D n ≤ setup.eval (workScale d) n := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
  apply Nat.add_le_add
  · apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
    simp only [Monomial.eval,pow_zero,one_mul,← mul_pow]
    exact Nat.add_le_add (D.charge_bound hz) ((D.last.gridCharge_bound hz).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right n (old_work_le hd)) _))
  rw [Monomial.eval,pow_zero,one_mul]
  exact Size.mul (D.last.area.trans (repetitions hz)) (Descent.checks_bound hz.large hz.degree)

variable {β : ℕ} [Cells β]

def leafWork (w : Monomial) := localWork.plus w

def leaf (hd : 5 ≤ d) (main : GI.CFSG.Factors)
    (T : TablesAt N μ n r (size.eval (Scales.mk d).P n)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n))
    (i : Subframe N μ M) (hz : M.Bounds n) (C : M.Chief) (x : M.VectorPair) :
    Stage d n r (Relative.presentation N) μ x.Good
      ((leafWork wt).eval (workScale d) n) (ct.eval (Scales.mk d).P n) := by
  let U := C.enumerationTable hd main
  have hv := visible U x (μ.comp i.into) i.fixed
    (i.fixed.trans (C.enumerationTable_fixed hd main))
  let a := T i hz (U.input x) hv (measure U hz x)
  let b := a.map (result := x.Good) (finish C.simple x) (U.correct x C.simple)
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  exact (b.charge (Fourth.fee U x)).widen
    ((Nat.add_le_add (fee U hz le_rfl x) le_rfl).trans (Monomial.plus_eval _ _ (work_pos d) h₂))
    le_rfl

section Tables

variable (T : TablesAt N μ n r (size.eval (Scales.mk d).P n)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n))
    (l : Descent.Denominator N μ)
    (i : Subframe N μ M) (hz : M.Bounds n) (C : M.Restriction) (x : M.VectorPair)

def collect (hd : 5 ≤ d) (main : GI.CFSG.Factors) (S : C.child.Chief) :
    Stage d n r (Relative.presentation N) μ (C.GoodGrid x.source x.target)
      (M.dimension^2 * (leafWork wt).eval (workScale d) n)
      (M.dimension^2 * ct.eval (Scales.mk d).P n) := by
  let A := leaf hd main T (child i C) (C.bounds hz) S
  let B := fun y => (A y).body
  refine ⟨(C.batch x.source x.target).substitute B,?_,?_⟩
  · intro f hf
    rw [Query.run_substitute]
    apply C.batch_exact
    intro y hy
    exact (A y).valid f fun z h => hf z (by
      rw [Query.requests_substitute]
      exact List.mem_flatMap.mpr ⟨y,hy,h⟩)
  intro f
  have h := (C.batch_bound x.source x.target (Query.induced B f) hz).substitute
    (fun y _ => (A y).priced f)
  simp only [Query.Limits.thenRun,Nat.zero_add] at h
  exact h

def submit (hs : M.action.Simple) (A : C.Grid) :
    Stage d n r (Relative.presentation N) μ
      (fun z => C.GoodGrid x.source x.target A → x.Good z)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n) := by
  by_cases ht : test l i C A = true
  · let t := T i hz (grid l i C A ht) (grid_visible l i C A ht) ((grid_measure l i C A ht hz).trans (size_le d hz.large))
    refine t.map (fun z => (M.clip z).data) ?_
    intro z hz h
    refine ⟨?_,(M.clip _).short⟩
    rw [Affine.Frame.clip_eq _ (by rw [Nat.card_eq_fintype_card,← sq]; exact hz.2)]
    exact hz.1.trans (grid_exact l i C A ht hs x h)
  exact (Stage.done M.reject.data
    (fun h => False.elim (ht (test_of_good l i C A x h)))).widen (Nat.zero_le _) (Nat.zero_le _)

end Tables

def work (wt : Monomial) := setup.plus ((Monomial.mk 0 13).product (leafWork wt))

theorem combined (hd : 5 ≤ d) (hz : M.Bounds n) (D : Affine.Frame.Chief.Descent M)
    (wt : Monomial) :
    feeFor D n + (M.dimension^2 * (leafWork wt).eval (workScale d) n +
      wt.eval (workScale d) n) ≤ (work wt).eval (workScale d) n := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have h := Monomial.plus_eval localWork wt (work_pos d) h₂
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
  rw [Monomial.product_eval]
  apply Nat.add_le_add (fee_bound hd hz D)
  rw [show (Monomial.mk 0 13).eval (workScale d) n = n^13 by
    rw [Monomial.eval,pow_zero,one_mul]]
  exact (Nat.add_le_add_left ((Nat.le_add_left _ _).trans h) _).trans (plus_one hz _)

def run (hd : 5 ≤ d) (main : GI.CFSG.Factors)
    (T : TablesAt N μ n r (size.eval (Scales.mk d).P n)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n))
    (l : Descent.Denominator N μ) :
    Descent.Enumeration.PrincipalAt N μ n r (work wt) (calls ct) := by
  intro M i hz hn hs x
  let D := Affine.Frame.Chief.descend M hs hn
  let b := collect T i hz D.last x hd main D.series
  let t := b.bind (result := x.Good) (submit T l i hz D.last x hs)
  refine (t.charge (feeFor D n)).widen (combined hd hz D wt) ?_
  rw [calls,Monomial.product_eval]
  simp only [Monomial.eval,pow_zero,one_mul]
  exact plus_one hz _

end GI.Vector.Homogeneous.Terminal.Principal.Enumeration
