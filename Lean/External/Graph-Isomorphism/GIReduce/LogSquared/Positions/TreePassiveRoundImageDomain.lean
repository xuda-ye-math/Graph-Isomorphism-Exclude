module

public import GIReduce.LogSquared.Positions.TreePassiveRoundImageRows

@[expose] public section

/-!
# Faithful domains and computed seeds on the comparison group
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup GI.Vector.Source GI.Service GI.LogSquared.Models
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {B I X : Type} [Group B] {T : I → Type} [∀ i, Group (T i)]
    [Fintype I] [DecidableEq I] [∀ i, DecidableEq (T i)]
    [Fintype X] [DecidableEq X] [DecidableEq B]
    (π : B →* ∀ i, T i) (D : Domain B X) (s : List B) (hs : listGroup s = ⊤)
    (tabs : ∀ i, CoverTable (T i))

local notation "depthX" => Fintype.card X^2
attribute [local instance] jointDefect_normal

variable [Finite B] [∀ i, Group.IsPerfect (T i)] (hp : Surjective π)
    {p k : ℕ} {w : I → ℕ} (models : ∀ i, NaturalCover (T i) p (w i))
    (kernel : ∀ i, Nat.card (imageRead π (Fintype.card X^2) i).ker ≤
      Nat.card (models i).field ^ ((models i).dimension*k))
open GI.Faithful.Enumeration

local notation "pairs" => imagePair π D s hs tabs hp models kernel
local notation "axes" => imageAxes π D s hs tabs hp models kernel
local notation "red₁" => reduceAxes π depthX
local notation "prod₁" => imageProduct π D s hs tabs hp models kernel
local notation "links" => axisLinks π D s hs tabs hp models kernel
local notation "defect" => defectList π D s hs tabs
local notation "rad₁" => radLinks π D s hs tabs
local notation "rows₁" => joinRows Finset.univ.toList links rad₁

def productDomain : Domain (Paired.product pairs π.ker) (Points (fun i => ↥(pairs i).position) X) :=
  let _ : ∀ i, Fintype (pairs i).position := fun i => (pairs i).table
  newDomain (D.restrict π.ker) (fun i => ↥(pairs i).position)

def comparisonDomain := bridgeDomain red₁ prod₁ D (productDomain π D s hs tabs hp models kernel)

def imageSeeds : Seeds (bridge red₁ prod₁) :=
  let _ : ∀ i, Fintype (pairs i).position := fun i => (pairs i).table
  coverSeeds red₁ prod₁ rows₁ defect (imageRows_match π D s hs tabs hp models kernel)
    (imageRows_top π D s hs tabs hp models kernel) (leftKernel_list π D s hs tabs)
    D (productDomain π D s hs tabs hp models kernel)

theorem comparisonDomain_size :
    (comparisonDomain π D s hs tabs hp models kernel).points.length =
      2 * Fintype.card X + (∑ i, Nat.card (pairs i).position) := by
  let _ : ∀ i, Fintype (pairs i).position := fun i => (pairs i).table
  rw [Domain.length,bridge_degree]
  simp only [Nat.card_eq_fintype_card]

theorem imageRows_size :
    (imageRows π D s hs tabs hp models kernel).length ≤
      (depthX + 1) * (∑ i, Nat.card (pairs i).position) + depthX + depthX := by
  rw [imageRows,coverRows,List.length_append,List.length_map,joinRows_length,
    Finset.sum_map_toList,Finset.mul_sum]
  exact Nat.add_le_add (Nat.add_le_add (Finset.sum_le_sum fun i _ =>
    axisLinks_size π D s hs tabs hp models kernel i) (radLinks_size π D s hs tabs))
    (defectList_size π D s hs tabs)

end Passive

end Mixed
end GI.LogSquared.Positions
end

