module

public import GIReduce.Bound.Enumeration.Ordinary.Relative.Principal

@[expose] public section

/-!
# From homogeneous table prices to a terminal vector solver

A restricted group may retain an invisible kernel. The table provider
receives the original dimension and all requests use the same cover.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Terminal.AffineSolve.Enumeration

open GI.Faithful GI.Tables GI.Bound GI.Enumeration GI.Vector.Affine.Job.Seed

variable {p d n u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {L : Type} [Group L] {N : Affine.Frame.{0,0} p P d} {μ : N.G →* L}
    {r r₀ : Rates} {w₀ c₀ wt ct : Monomial}

variable {β : ℕ} [Cells β]

def work (w : Monomial) := Descent.Enumeration.directWork (Principal.Enumeration.work w) w

def time (r₀ : Rates) (w₀ c₀ : Monomial) := work (Lift.uniformWork r₀ Principal.Enumeration.size w₀ c₀)

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

def run (hd : 5 ≤ d) (main : GI.CFSG.Factors)
    (hn : N.Bounds n) (h : μ.ker ≤ N.action.left.ker)
    (l : Descent.Denominator N μ)
    (T : TablesAt N μ n r (Principal.Enumeration.size.eval (Scales.mk d).P n)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n)) (y : N.VectorPair) :
    Stage d n r (Relative.presentation N) μ y.Good
      ((work wt).eval (workScale d) n) ((calls ct).eval (Scales.mk d).P n) :=
  Descent.Enumeration.directDispatch hd main hn h l.gens l.generated l.short
    (Principal.Enumeration.run hd main T l)
    (TablesAt.restrict T ((fullFits hn.large).trans (Principal.Enumeration.size_le d hn.large))) y

def vector (hd : 5 ≤ d) (main : GI.CFSG.Factors)
    (get : Terminal.Enumeration.MatchProvider r d) (price : Uniform d r r₀ w₀ c₀)
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u}
    (S : A.LiftList C) (hn : N.Bounds n) (y : N.VectorPair) :
    Stage d n (rates r₀) (Relative.presentation N) A.denote y.Good
      ((time r₀ w₀ c₀).eval (workScale d) n) ((count r).eval (Scales.mk d).P n) :=
  run hd main hn (A.joint_kernel.le.trans inf_le_right)
    ⟨S.relations,S.relations_exact,S.relations_length⟩
    (Lift.Enumeration.tablesUniform get N A.denote hd A.bounded hn Principal.Enumeration.size r₀ w₀ c₀
      price.bits price.operation price.work price.calls le_rfl) y

end GI.Vector.Homogeneous.Terminal.AffineSolve.Enumeration
