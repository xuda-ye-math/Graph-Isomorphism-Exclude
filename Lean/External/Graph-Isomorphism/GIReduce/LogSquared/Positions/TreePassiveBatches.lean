module

public import GIReduce.LogSquared.Positions.TreePassiveLock

@[expose] public section

/-!
# Necessary batch tests on an arbitrary node with a passive projection
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup Batch
variable {S I Q : Type} [Group S] [Group Q] {T : I → Type} [∀ i, Group (T i)]
    (A : Named S I) (π : S →* Q) (f : ∀ i, S →* T i)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable [Fintype I] [DecidableEq I] {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (x y : V)
    (K : Finset I → Subgroup S) [∀ B, (K B).Normal]
    (E : ∀ B, R.Corrections ⊤ (R.orbitSpan (K B) x))
    (d : ∀ B, Step R (K B) x y) (w : I → ℕ) (M t : ℕ)

def condition (B : Finset I) :=
  Step.candidate (E B) (supported π f B)
    (Focus.marksAt A (sourceGroup R (K B) x).subtype B t Test.familyCap) (d B)

def common :=
  Across.condition (condition A π f R x y K E d t) (FrameTree.batches w Finset.univ M t)

theorem common_necessary : mixedSet R.action C x y ⊆ common A π f R x y K E d w M t :=
  fun _ hg B _ => Step.necessary _ _ _ (d B) hg

variable (c : GeneratorCoset S) (he : c.solutions = common A π f R x y K E d w M t)

include he in
theorem difference (B : Finset I) (hb : B ∈ FrameTree.batches w Finset.univ M t)
    (g : S) (hg : g ∈ listGroup c.generators) :
    g ∈ homogeneous (E B) (supported π f B)
      (Focus.marksAt A (sourceGroup R (K B) x).subtype B t Test.familyCap) := by
  have ha : c.rep ∈ common A π f R x y K E d w M t := he ▸ mem_rightSet_self _ _
  have hv : g*c.rep ∈ common A π f R x y K E d w M t :=
    he ▸ (mul_mem_rightSet g _ _).mpr hg
  exact Step.difference _ _ _ (d B) (ha B hb) (hv B hb)

end Passive

end Mixed
end GI.LogSquared.Positions
end

