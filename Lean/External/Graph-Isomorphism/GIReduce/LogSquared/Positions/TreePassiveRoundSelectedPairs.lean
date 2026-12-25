module

public import GIReduce.LogSquared.Positions.TreePassiveRoundPickedKernel

@[expose] public section

/-!
# Specialize the product map and the enumerated positions to the survivors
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
    [DecidableEq X] [DecidableEq G] (D : Domain G X)
    [DecidableEq (Survivors P tables b r)] [Fintype (Survivors P tables b r)]
    (s : List (retained q P (discarded P tables b r))) (hs : listGroup s = ⊤)
    (hk : 1 ≤ k)
    (polar : ∀ j : Survivors P tables b r, ∀ M, (pickedModel P tables b j).2 = .quad M →
      Nat.card (imageRead (remainder q P (discarded P tables b r)) (Fintype.card X^2) j).ker ≤
        Nat.card (models j).field ^ ((models j).dimension*k))
local notation "π₀" => remainder q P (discarded P tables b r)
local notation "B₀" => retained q P (discarded P tables b r)
local notation "depthX" => Fintype.card X^2
local notation "tabs₀" => (fun j : Survivors P tables b r => tables (Subtype.val j))
local notation "onto₀" => remainder_onto q hq P (discarded P tables b r)
local notation "kernel₀" => (fun j : Survivors P tables b r =>
  picked_kernel q hq P main tables b c models (D.restrict B₀) hk j (polar j))

attribute [local instance] jointDefect_normal

def selectedPairs :=
  imagePair π₀ (D.restrict B₀) s hs tabs₀ onto₀ models kernel₀

local notation "newPairs" => selectedPairs q hq P main tables b c models D s hs hk polar

theorem selectedPairs_bound (j : Survivors P tables b r) : (newPairs j).KernelBound k :=
  imagePair_bound π₀ (D.restrict B₀) s hs tabs₀ onto₀ models kernel₀ j

def selectedProduct : Paired.product newPairs (π₀).ker →* residual π₀ depthX :=
  imageProduct π₀ (D.restrict B₀) s hs tabs₀ onto₀ models kernel₀

theorem selectedProduct_onto :
    Surjective (selectedProduct q hq P main tables b c models D s hs hk polar) :=
  imageProduct_onto π₀ (D.restrict B₀) s hs tabs₀ onto₀ models kernel₀

end Passive

end Mixed
end GI.LogSquared.Positions
end

