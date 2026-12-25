module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Principal
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Direct
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Lift.Uniform
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Kernel

@[expose] public section

/-!
# Complete affine transport from matching visible tables

All simple translations, principal or otherwise, share one visible
table service. The service accepts the larger of the two size caps.
The attached permutation cover needs no composition factor bound.
The proof of the call estimate permits a separate exponent for each
degree, while the bit and operation budgets stay fixed.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Terminal.AffineSolve

open GI.Faithful GI.Tables GI.Bound GI.Quartic GI.Vector.Affine.Job.Seed

variable {p d n u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {L : Type} [Group L] {N : Affine.Frame.{0,0} p P d} {μ : N.G →* L}
    {r r₀ : Rates} {w₀ c₀ wt ct : Monomial}

def work (w : Monomial) := Descent.directWork (Principal.work w) w
def calls (c : Monomial) := Descent.combinedCalls (Principal.calls c) c
def capped (c : Monomial) := Descent.paddedCalls (Principal.calls c) c

set_option exponentiation.threshold 1024 in
theorem fullFits (hn : 16 ≤ n) :
    fullTableSize.eval (Scales.mk d).P n ≤ Principal.size.eval (Scales.mk d).P n := by
  rw [fullTableSize,Principal.size,Monomial.eval,Monomial.eval]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le hn) (by decide))

def run (hd : 5 ≤ d) (main : GI.CFSG.Factors)
    (hn : N.Bounds n) (h : μ.ker ≤ N.action.left.ker)
    (l : Descent.Denominator N μ)
    (T : TablesAt N μ n r (Principal.size.eval (Scales.mk d).P n)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n)) (y : N.VectorPair) :
    Stage d n r (Relative.presentation N) μ y.Good
      ((work wt).eval (workScale d) n) ((calls ct).eval (Scales.mk d).P n) :=
  Descent.directDispatch hd hn h l.gens l.generated l.short
    (Principal.run hd main T l) (TablesAt.restrict T (fullFits hn.large)) y

structure Uniform (d : ℕ) (r r₀ : Rates) (w₀ c₀ : Monomial) : Prop where
  bits : r.localPrice.bits = r₀.localPrice.bits
  operation : r.operation = r₀.operation
  work : ∀ m ≥ 16, r.mixed.work.eval (Scales.mk d).F m ≤ w₀.eval (workScale d) m
  calls : ∀ m ≥ 16, r.localPrice.calls.eval (Scales.mk d).P m ≤ c₀.eval (requestScale d) m

def rates (r₀ : Rates) := Lift.rates r₀ Principal.size
def time (r₀ : Rates) (w₀ c₀ : Monomial) := work (Lift.uniformWork r₀ Principal.size w₀ c₀)
def count (r : Rates) := calls (Lift.calls r Principal.size)
def cap (c₀ : Monomial) := capped (c₀.substitute Principal.size)

set_option exponentiation.threshold 1024 in
theorem count_le (hd : 5 ≤ d) (hn : 16 ≤ n) (h : Uniform d r r₀ w₀ c₀) :
    (count r).eval (Scales.mk d).P n ≤ (cap c₀).eval (requestScale d) n := by
  have hm : 16 ≤ Principal.size.eval (Scales.mk d).P n := by
    rw [Principal.size,Monomial.eval,pow_zero,one_mul]
    exact hn.trans (Nat.le_self_pow (by decide) _)
  have hl := Lift.calls_bound hd hm h.calls
  exact Descent.pairedCalls_le hn (Principal.calls_le hl) hl

def vector (hd : 5 ≤ d) (main : GI.CFSG.Factors)
    (get : MatchProvider r d) (price : Uniform d r r₀ w₀ c₀)
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u}
    (S : A.LiftList C) (hn : N.Bounds n) (y : N.VectorPair) :
    Stage d n (rates r₀) (Relative.presentation N) A.denote y.Good
      ((time r₀ w₀ c₀).eval (workScale d) n) ((count r).eval (Scales.mk d).P n) :=
  run hd main hn (A.joint_kernel.le.trans inf_le_right)
    ⟨S.relations,S.relations_exact,S.relations_length⟩
    (Lift.tablesUniform get N A.denote hd A.bounded hn Principal.size r₀ w₀ c₀
      price.bits price.operation price.work price.calls le_rfl) y

end GI.Vector.Homogeneous.Terminal.AffineSolve
