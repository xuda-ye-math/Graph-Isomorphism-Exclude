module

public import GIReduce.LogSquared.Coordinates.OrderedBlocks
public import GIReduce.Algebra.Finite.Affine.Add

@[expose] public section

/-!
# Orbit scan and joint generators from the actual restricted subgroup
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

variable (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)

open GI.FiniteAlgebra.Transport

variable [Fintype (Whole C c main O)]

variable (s : List R.group) (hs : listGroup s = R.limit c main O)

abbrev inside := asMembers (R.limit c main O) s hs

omit [Fintype (Whole C c main O)] in
theorem inside_top : listGroup (R.inside c main O s hs) = ⊤ :=
  asMembers_generated _ _ hs

def scanBlocks : SlotOrbit (R.blockPerm c main O) :=
  SlotOrbit.scan _ (R.inside c main O s hs) (R.inside_top c main O s hs)
    (R.blockList c main O) (R.listed c main O)

abbrev φ := R.actual c main O (R.scanBlocks c main O s hs)

def joint := (R.inside c main O s hs).map (R.φ c main O s hs)

theorem joint_exact : listGroup (R.joint c main O s hs) = (R.φ c main O s hs).range := by
  rw [joint,listGroup_map,R.inside_top,Subgroup.map_top]

theorem joint_size : (R.joint c main O s hs).length = s.length := by
  rw [joint,List.length_map,inside,asMembers,List.length_map,List.length_attach]
end Row

end Native
end

end GI.LogSquared.Coordinates
