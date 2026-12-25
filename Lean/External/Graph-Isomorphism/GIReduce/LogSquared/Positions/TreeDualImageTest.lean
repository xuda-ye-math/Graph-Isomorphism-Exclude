module

public import GIReduce.LogSquared.Positions.TreeDualImageSweep

@[expose] public section

/-!
# The discrepancy cut is testable on the original basis and kernel generators
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function GI.FiniteAlgebra GI.LogSquared.Classical.Natural
variable {G H Q U : Type} [Group G] [Group H] [Group Q] [Group U]
    {p M : ℕ} (f : G →* H) (δ : G →* Q)
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (A : ProjectiveRight F G V)


variable (h : ImageLayer f δ p M) (hs : scalarOn δ A)

open Module GI.Service GI.LogSquared.Coordinates
variable {b : ℕ} (a : Basis (Fin b) F V) [DecidableEq F]
    (s : List f.ker) (hs₀ : listGroup s = ⊤)
local notation "L₀" => commutingPart f δ A h hs

def commutesTest (x : G) := s.all (fun k => Batch.same A a x k.val)

include hs₀ in
theorem commutesTest_iff (x : G) : commutesTest f A a s x ↔ x ∈ L₀ := by
  simp only [commutesTest,List.all_eq_true,Batch.same_iff]
  refine ⟨fun he => ?_,fun hx k _ => (commuting_iff _ _ _ _ _ x).mp hx k.val k.property⟩
  let R := imagePair f δ A h hs
  have hl : listGroup s ≤ (R.hom x).ker := by
    apply (Subgroup.closure_le _).mpr
    intro k hk
    exact MonoidHom.mem_ker.mpr (R.exact_one x k (fun v => by
      rw [Units.val_one,one_smul]; exact he k hk v))
  rw [hs₀] at hl
  exact MonoidHom.mem_ker.mpr (MonoidHom.ext fun k => MonoidHom.mem_ker.mp (hl (mem_top k)))

variable (roots : List G)

include hs₀ in
def imageTails := tails L₀ _ (commutesTest_iff f δ A h hs a s hs₀) roots M

include hs₀ in
def imageGens := smallGenerators L₀ _ (commutesTest_iff f δ A h hs a s hs₀) roots M

include hs₀ in
theorem image_lists [Finite G] (ht : listGroup roots = ⊤) :
    RightCosets.Output L₀ (imageTails f δ A h hs a s hs₀ roots)
      (imageGens f δ A h hs a s hs₀ roots) ∧
      (imageTails f δ A h hs a s hs₀ roots).length ≤ M := by
  have hu := (commuting_index f δ A h hs).trans h.mass
  have ho := RightCosets.output L₀ _ (commutesTest_iff f δ A h hs a s hs₀) roots M ht hu
  exact ⟨ho,(RightCosets.count L₀ ho.distinct ho.covers).le.trans hu⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

