module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Image
public import GIReduce.Position.Budget.Effective

@[expose] public section

/-!
# One local position test on the entire label stabilizer

The position count controls the recursion directly. The work field of
the line answer records the executed internal requests, before adding
the pivot and the genuine scalar recovery. It is not a bit cost.
-/

noncomputable section

namespace GI.Position.Batches.Mixed

open Module BudgetTest Primitive GI.FiniteAlgebra GI.FiniteAlgebra.Transport

def localRequestBound (s ℓ : ℕ) : ℕ := 2^(((2*localScale+245)*4097)*(s+ℓ^3))

namespace Node

variable {G P ι F : Type} {s ℓ : ℕ} [Group G] [DecidableEq ι] [Field F]
  [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G] [Finite F]
  {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)
  (M : Node.{0} G ι P F (ℓ+height s)) (hl : 0 < ℓ)
  (hd : M.degree ≤ s) (hg : Pick.SimpleBound ℓ (M.A.outer M.η).range)

def localSolve : Dispatch.Result M.solutions 0 (localRequestBound s ℓ) := by
  let rule := (localRule : CoverRule.{0} G ι P F (ℓ+height s))
  let ops := Operations.ofFieldBasis.{0} P e
  have ht := Nat.add_pos_left hl (height s)
  have h := hd.trans ((height_bound s).le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left _ ℓ)))
  have he := effective_local_transport e M hl hd hg
  refine ⟨(rule.execute ops e ht M h).answer,he.1,rule.requests ops e ht ⟨M,h⟩,?_⟩
  rw [add_zero,zero_add,mul_one]
  exact he.2.2

theorem localSolve_short : Short (M.localSolve e hl hd hg).answer :=
  (effective_local_transport e M hl hd hg).2.1

end Node
end GI.Position.Batches.Mixed

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Action.Formal

open GI.FiniteAlgebra GI.Position.Batches.Mixed GI.Primitive Module

variable {p d ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {X G ι : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {A : C.Action i F V} {Y : Layout G X ι} (D : A.Formal ⊤ Y ℓ)
    [DecidableEq G] [Finite G] [DecidableEq F] [Finite F]
    [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)
    (hl : 0 < ℓ) (hd : d.factorial ≤ 2^ℓ) (hg : GammaHat d N.G)

/-- Pull the complete projective answer back, including the kernel of
the action. There is one test, also for an empty set of positions. -/
def localLines (v w : V) :
    Dispatch.Result (A.lines v w) 0 (localRequestBound (Fintype.card X) ℓ) := by
  let D' := D.widen (Nat.le_add_right ℓ (height (Fintype.card X)))
  letI := D'.pointType
  let M := D'.node v w 1
  have hs : Pick.SimpleBound ℓ (M.A.outer M.η).range :=
    Pick.SimpleBound.gamma (D'.gamma v w 1 hg) hd
  let r := M.localSolve e hl le_rfl hs
  let K : Subgroup (C.labels.stabilizer i) := ⊤
  let u := N.numbered.toPerm.comp ((C.labels.stabilizer i).subtype.comp K.subtype)
  have hu : Function.Injective u := N.numberedDomain.faithful.comp
    ((C.labels.stabilizer i).subtype_injective.comp K.subtype_injective)
  let z := (M.pull u hu D'.φ D'.gens D'.generated D'.onto r).replace
    ((Set.ext (D'.same v w 1)).trans (A.test_eq v w K 1))
  exact (Dispatch.Result.embed 1 z).replace
    (Set.inter_eq_self_of_subset_left fun _ _ => Subgroup.mem_top _)

/-- Restore the actual scalar on the coordinate, then compress the
answer on the original faithful permutation domain. -/
def localEntry (x : N.VectorPair) :
    C.Local x i (localRequestBound (Fintype.card X) ℓ + D.n + (k+1)^30) :=
  A.entry D.basis e x hg (D.localLines e hl hd hg (A.π x.source) (A.π x.target))

end GI.Vector.Affine.Frame.Coordinate.Chart.Action.Formal
