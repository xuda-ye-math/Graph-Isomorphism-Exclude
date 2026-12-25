module

public import GIReduce.LogSquared.Positions.TreeCutPipeline
public import GIReduce.Vector.Affine.Cuts.Select

@[expose] public section

/-!
# Restoring a compact reply after a computed prime-field cut
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Service GI.Vector.Affine GI.Vector.Affine.Search
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (x : Job N)
    (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
    (A : Node N.G (Fintype.card P))

open GI.LogSquared.Classical.Natural
variable {K Q : Type} [Group K] {R : Q → Type} {fee : Q → ℕ}
    (j : N.G →* K) (hj : Function.Injective j)

variable (C : N.Cut) (c : GeneratorCoset N.G)
    (hc : c.solutions = (x.quotient C).solutions)

def restoreFrame (r : Stack.Reply (x.residual C c hc).solutions) :
    Stack.Reply x.solutions where
  answer := Dispatch.Result.shift (listGroup c.generators).subtype c.rep r.answer
  sound := by
    erw [Dispatch.Result.shift_exact,r.sound,x.residual_exact,Dispatch.Result.shifted_hits]
    exact Set.inter_eq_left.mpr (x.subset_first C c hc)
  short := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp ht
    rw [List.length_map]
    exact (r.short z hz).trans (Subgroup.card_le_card_group (listGroup c.generators))

def primeLeaf (leaf : Simple (ZMod p) K R fee 1) (l : List (Probe K))
    (sol : Group.IsSolvable (joint l)) (h : N.action.Simple) :
    Plan R fee x.solutions N.dimension := by
  rw [N.dimension_eq]
  refine leafPlan x j hj ?_ leaf l sol
  intro U hu
  apply h U
  rintro g _ ⟨v,hv,rfl⟩
  exact hu g v hv

def zeroFrame (h : ¬ 0 < N.dimension) : Plan R fee x.solutions N.dimension := by
  have ht := not_nontrivial_iff_subsingleton.mp (mt N.dimension_pos_iff.mpr h)
  rw [N.dimension_eq]
  exact fast x (x.constant fun _ => Subsingleton.elim _ _)

end Cut

end Mixed
end GI.LogSquared.Positions
end

