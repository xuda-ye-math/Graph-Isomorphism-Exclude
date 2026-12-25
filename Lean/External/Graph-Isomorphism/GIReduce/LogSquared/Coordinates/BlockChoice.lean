module

public import GIReduce.LogSquared.Coordinates.WholeChoice

@[expose] public section

/-! # A chart on a block in the given orbit order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Models GI.Vector.Coordinates GI.FiniteAlgebra
open GI.Vector.Affine GI.Vector.Source Equiv
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief} [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C) (c : CoverFacts) (main : GI.CFSG) (O : SlotOrbit C.activePerm)

def wholePick (x : Whole C c main O) :
    ChartPick (WholeGroup c main O x) (localWeight C O (localKind C c main O x))
      (Cutoff.threshold N.action.weight) p False := by
  have hk := (kept_stable C x.val c main O (O.transport x.val)).mpr x.property
  rw [O.kind_target] at hk
  exact retainedPick c main O _ hk (congrArg O.embed (O.kind_embed _))

def blockPick (x : R.Blocks c main O) :
    ChartPick (R.Local c main O x) (R.weight c main O (.inl x))
      (Cutoff.threshold N.action.weight) p False := by
  cases x with
  | inl i => exact ⟨R.lightChart i,fun h => ((R.light i).not_ge h).elim,False.elim⟩
  | inr i => exact wholePick c main O i

end Row

end GI.LogSquared.Coordinates.Native
end
