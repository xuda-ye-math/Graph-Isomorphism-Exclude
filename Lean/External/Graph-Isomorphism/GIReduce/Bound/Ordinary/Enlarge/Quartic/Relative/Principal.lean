module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Assemble
public import GIReduce.Vector.Affine.Quartic.Charge
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Dispatch

@[expose] public section

/-!
# Principal transport on the common ambient cover

Chief descent is run once. The square of the original dimension
bounds the number of final homogeneous solves, and one further
table recovers the requested coset. Every nonempty grid entry is
checked for containment of the original denominator.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Terminal.Principal

open GI.Faithful GI.Tables GI.Bound GI.Quartic

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {L : Type} [Group L] {M N : Affine.Frame.{0,0} p P d} {μ : N.G →* L}
    {r : Rates} {wt ct : Monomial}

def setup := ((Monomial.mk 0 33).plus ⟨64,64⟩).plus ⟨0,268⟩

def work (wt : Monomial) := setup.plus ((Monomial.mk 0 13).product (leafWork wt))

def calls (ct : Monomial) := (Monomial.mk 0 13).product ct

variable [DecidableEq P]

def feeFor (D : Affine.Frame.Chief.Descent M) (n : ℕ) :=
  D.charge + D.last.gridCharge n + D.last.pairs.length * Descent.checks (Fintype.card P)

omit [DecidableEq P] in
theorem repetitions (hz : M.Bounds n) : M.dimension^2 ≤ n^12 :=
  (Nat.pow_le_pow_left hz.dimension _).trans_eq (pow_mul _ 6 2).symm

omit [DecidableEq P] in
theorem plus_one (hz : M.Bounds n) (w : ℕ) :
    M.dimension^2 * w + w ≤ n^13 * w := by
  rw [← Nat.succ_mul]
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  exact Nat.mul_le_mul_right _ (Size.plus h₂ (repetitions hz)
    (Size.one ((by decide : 1 ≤ 2).trans h₂)))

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

theorem calls_le {c c₀ : Monomial}
    (h : c.eval (Scales.mk d).P n ≤ c₀.eval (requestScale d) n) :
    (calls c).eval (Scales.mk d).P n ≤ (calls c₀).eval (requestScale d) n := by
  rw [calls,calls,Monomial.product_eval,Monomial.product_eval]
  simp only [Monomial.eval,pow_zero,one_mul]
  exact Nat.mul_le_mul_left _ h

def run (hd : 5 ≤ d) (main : GI.CFSG.Factors)
    (T : TablesAt N μ n r (size.eval (Scales.mk d).P n)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n))
    (l : Descent.Denominator N μ) :
    Descent.PrincipalAt N μ n r (work wt) (calls ct) := by
  intro M i hz hn hs x
  let D := Affine.Frame.Chief.descend M hs hn
  let b := collect T i hz D.last x hd main D.series
  let t := b.bind (result := x.Good) (submit T l i hz D.last x hs)
  refine (t.charge (feeFor D n)).widen (combined hd hz D wt) ?_
  rw [calls,Monomial.product_eval]
  simp only [Monomial.eval,pow_zero,one_mul]
  exact plus_one hz _

end GI.Vector.Homogeneous.Terminal.Principal
