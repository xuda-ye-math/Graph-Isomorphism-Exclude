module

public import GIReduce.LogSquared.Coordinates.RefinedWhole
public import GIReduce.LogSquared.Coordinates.SubsetAt
public import GIReduce.LogSquared.Coordinates.FixedSpan

@[expose] public section

/-! # Recover one of the four quotients from the generators fixing its actual subset -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.LogSquared.Models
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)

open GI.Vector.Coordinates GI.Vector.Affine.Frame GI.FiniteAlgebra Module
open FourthPower Decompose Decompose.Effective
open scoped _root_.Classical

namespace Physical
variable (c : CoverFacts) (main : GI.CFSG) (r : Physical.Row C c main)


variable (i : C.activeSlots) (hi : compress C i) (k : Fin 4)

abbrev equations := kernelRows C i hi (retained C c main r i hi k)

theorem representsKey :
    Partial.Represents (C.readActive i) (((simpleSlots C).pieces i).q (keys C c main r i k)).ker
      (equations C c main r i hi k) (ZMod p) := by
  let S := alternatingSlot C i hi
  let B : S.Label := ((simpleSlots C).optional i).read hi (keys C c main r i k)
  have he : (((simpleSlots C).pieces i).q (keys C c main r i k)).ker =
      Alternating.kernel S.ρ B.val := by
    ext v
    exact (((simpleSlots C).optional i).yes hi _ v).trans (S.q_zero B v)
  rw [he]
  have hb : B.val.card = Nat.card S.Ω ∨ B.val.card + 5 ≤ Nat.card S.Ω := by
    rw [S.card B]
    exact S.chosen.1
  exact represents C i hi B.val hb

theorem retainedProjector :
    ∃ T, C.readActive i T = Partial.projector N.coords.endomorphisms
        (equations C c main r i hi k) ∧
      PreservesQuotient (((simpleSlots C).pieces i).q (keys C c main r i k)) T := by
  obtain ⟨T,ht,hq,hzero⟩ := Partial.local_projector _ (C.readActive_injective i)
    (C.readActive_mul i) _ _ _ (((simpleSlots C).pieces i).onto (keys C c main r i k))
    (representsKey C c main r i hi k)
  exact ⟨T,ht,hq,hzero⟩

def oneFactor := (retainedProjector C c main r i hi k).choose

end Physical

end GI.LogSquared.Coordinates.Native
end
