module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Answer
public import GIReduce.Algebra.Finite.Cost.Permutation.Transversal

@[expose] public section

/-!
# An effective small-index exit on a possibly nonsolvable image

A supplied list gives a subgroup on which only the linear image
needs to be solvable. Compute right cosets of this subgroup in
the permutation cover. Shift the target, solve separately, and
merge every successful answer inside the original cover.
-/

namespace GI.Vector.Homogeneous.Relative.Enumerate

open GI.Faithful GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Position.Batches

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (l : List N.G) (hs : Group.IsSolvable (N.restrict l).action.left.range)
    (y : N.VectorPair)

def shift (g : N.G) : (N.restrict l).VectorPair where
  source := y.source
  target := N.action.act g⁻¹ y.target
  left := y.left
  right := fun h => y.right (by
    change N.action.act g⁻¹ y.target = (0 : N.V) at h
    rw [← N.action.act_one y.target,← inv_mul_cancel g,N.action.act_mul,h,map_zero])

theorem shifted (g : N.G) : (shift l y g).solutions =
    {x : listGroup l | x.val * g ∈ y.solutions} := by
  ext x
  change N.action.act x.val y.source = N.action.act g⁻¹ y.target ↔
    N.action.act (x.val*g) y.source = y.target
  rw [N.action.act_mul]
  exact eq_comm.trans (N.action.vectors.act_eq_iff _ _ g).symm

theorem closed : TernaryClosed y.solutions :=
  fun _ _ _ hg hh hk => N.action.vectors.act_ternary hg hh hk

variable [DecidableEq P]

def child (g : N.G) :
    Dispatch.Result {x : listGroup l | x.val*g ∈ y.solutions} 0 ((N.dimension+1)^30) :=
  (Direct.run hs (shift l y g)).replace (by
    exact (Direct.exact_equation hs _).trans (shifted l y g))

def index (N : GI.Vector.Affine.Frame.{0,0} p P d) (l : List N.G) :=
  N.domain.order N.gens / N.domain.order l

theorem index_eq : index N l = (listGroup l).index := by
  rw [index,N.domain.order_eq,N.domain.order_eq,N.generated,Subgroup.card_top]
  exact (congrArg (· / Nat.card (listGroup l)) (listGroup l).index_mul_card.symm).trans
    (Nat.mul_div_cancel _ Nat.card_pos)

def reps (N : GI.Vector.Affine.Frame.{0,0} p P d) (l : List N.G) :=
  transversals N.gens (index N l) N.π N.points N.faithful N.full l

theorem covers :
    (reps N l).length ≤ index N l ∧ Covers (listGroup l) (reps N l) :=
  transversals_spec N.gens _ N.π N.points N.faithful N.full l N.generated (index_eq l).ge

def merged : Dispatch.Result y.solutions 0 (index N l * ((N.dimension+1)^30)) :=
  let a := Dispatch.Result.gather (listGroup l) (child l hs y) _ (covers l).2 (closed y)
  (a.relax (Nat.mul_le_mul_right _ (covers l).1)).shorten N.π N.points N.faithful N.full

theorem correct : y.Good (merged l hs y).answer := by
  refine ⟨(merged l hs y).correct,?_⟩
  exact fun _ hz => Dispatch.Result.short _ N.π N.points N.faithful N.full hz

end GI.Vector.Homogeneous.Relative.Enumerate
