module

public import GIReduce.LogSquared.Positions.TreePassiveRoundRotate

@[expose] public section

/-!
# Reduce the primary-kernel proof to centrality on irreducible sections of the perfect lift
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup
variable {B I P : Type} [Group B] [Group P] {U : I → Type} [∀ i, Group (U i)]
    (A : Named B I) (σ : B →* P) (label : ∀ i, B →* U i)
    (data : Labels A σ label)

open GI.Abelian.Types GI.FiniteAlgebra Movement
variable (F R : Subgroup B) {p : ℕ} [Fact p.Prime]
    [Fintype I] [∀ i, Finite (A.E i)] [∀ i, CharP (A.E i) p]

def centralOnSteps := ∀ i, ∀ U W : Submodule (A.E i) (A.V i), ∀ h : Step (A.action i) F U W,
  ∀ x ∈ R.subgroupOf F, ∀ y, Commute (Test.matrix (onStep (A.action i) F h) x)
    (Test.matrix (onStep (A.action i) F h) y)

omit [Fintype I] in
theorem local_silence [F.Normal] [R.Normal] [Group.IsPerfect F]
    (hs : centralOnSteps A F R) : primaryOn A p ⁅F,R⁆ := by
  intro x hx i
  let _ : Finite (A.V i) := Module.finite_of_finite (A.E i)
  obtain ⟨n,L,hL⟩ := exists_flag (A.action i) F
  refine ⟨n,fun v => silent_primary (A.action i) F ⁅F,R⁆ L ?_ hx v⟩
  intro j
  apply (step_ker (A.action i) F (hL j) (commutator_le_left F R)).mpr
  exact defect_vanish F R _ (hs i _ _ (hL j))

include data in
theorem local_primary [F.Normal] [R.Normal] [Group.IsPerfect F]
    [Finite B] [Group.IsSolvable σ.range] (hs : centralOnSteps A F R) :
    IsPGroup p ↥(⁅F,R⁆ : Subgroup B) := by
  refine primary_commutator (matrixRead A) F R
    (primary_image A (local_silence A F R hs)) ?_
  exact (inf_le_inf ((commutator_le_left F R).trans (perfect_silent σ F)) le_rfl).trans
    (matrix_central A σ label data)

include data in
theorem residual_primary [Finite B] [Group.IsSolvable σ.range]
    {J : Type} {T : J → Type} [∀ j, Group (T j)]
    (π : B →* ∀ j, T j) (m : ℕ) (hb : Nat.card B ≤ 2^m)
    (hs : ∀ j, centralOnSteps A (terminalAxis π m j) π.ker) :
    IsPGroup p (jointDefect π m) := by
  apply jointDefect_primary
  intro j
  let _ := terminal_normal π m j
  let _ := terminal_perfect π m j hb
  exact local_primary A σ label data _ _ (hs j)

end Passive

end Mixed
end GI.LogSquared.Positions
end

