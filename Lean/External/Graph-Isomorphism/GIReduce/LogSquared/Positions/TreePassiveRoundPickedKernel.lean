module

public import GIReduce.LogSquared.Positions.TreePassiveRoundScanPrimeBound

@[expose] public section

/-!
# Discharge the image estimate on the actual selected quotient for all nonpolar tags
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree
variable {G Q : Type} [Group G] [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    (omitSet : Finset (Index P))
open Subgroup

variable {I : Type} [Fintype I] (A : Named G I) (t : ℕ)
    [Finite G] [∀ i, Finite (A.E i)] (main : CFSG)
    (h : Gap A ⊤ t) {r : ℕ} (hw : ∀ i, A.width i ≤ r)

open GI.LogSquared.Models
variable [∀ i, DecidableEq (simpleType P i)] (tables : ∀ i, CoverTable (simpleType P i))
    (b : ℕ)

open GI.Service
variable (c : CoverFacts) {p k : ℕ}
    (models : ∀ j : Survivors P tables b r, NaturalCover (simpleType P j.val)
      p (pickedWidth P tables b j)) {X : Type} [Fintype X]
    (D : Domain (retained q P (discarded P tables b r)) X)
local notation "π₀" => remainder q P (discarded P tables b r)
local notation "depthX" => Fintype.card X^2

include hq c main D in
theorem picked_kernel (hk : 1 ≤ k) (j : Survivors P tables b r)
    (polar : ∀ M, (pickedModel P tables b j).2 = .quad M →
      Nat.card (imageRead π₀ depthX j).ker ≤
        Nat.card (models j).field ^ ((models j).dimension*k)) :
    Nat.card (imageRead π₀ depthX j).ker ≤
      Nat.card (models j).field ^ ((models j).dimension*k) := by
  have := liftImage_perfect π₀ depthX j (degree_depth D)
  exact scan_prime_bound c (picked_ready P main tables b c j) (imageRead π₀ depthX j)
    (image_onto π₀ (remainder_onto q hq P _) depthX j)
    (image_central π₀ depthX j) (models j) hk rfl polar

include hq c main D in
theorem picked_kernel_four (j : Survivors P tables b r)
    (polar : ∀ M, (pickedModel P tables b j).2 = .quad M →
      Nat.card (imageRead π₀ depthX j).ker ≤ 4) :
    Nat.card (imageRead π₀ depthX j).ker ≤
      Nat.card (models j).field ^ ((models j).dimension*1) :=
  picked_kernel q hq P main tables b c models D le_rfl j
    (fun M hM => small_kernel _ (models j) (polar M hM))

end Passive

end Mixed
end GI.LogSquared.Positions
end

