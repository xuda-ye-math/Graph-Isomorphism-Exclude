module

public import GIReduce.LogSquared.Positions.TreeDualNext

@[expose] public section

/-!
# Halve the next named matrix cost for any subgroup of the new product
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

open Function
variable {I H P : Type} [Group H] [Group P] {r p : ℕ}
    {G L : I → Type} [∀ i, Group (G i)] [∀ i, Group (L i)]
    {J : I → Type} {T : ∀ i, J i → Type} [∀ i j, Group (T i j)]
    (s : ∀ i, Site (G i) (L i) (T i) (sectionBits r)) (f : ∀ i, H →* G i)

variable (q : H →* P)
local notation "U" => axisAt s f
local notation "R" => MonoidHom.ker (gate s f)

variable [∀ i, Fintype (J i)] {w : I → ℕ}
    (a : ∀ i, Account p r (w i) (s i))
local notation "Y" => leaders (axisAt s f)

variable [Fintype I] [∀ i j, IsSimpleGroup (T i j)]
    [∀ i j, Group.IsPerfect (T i j)] [∀ i j, Finite (T i j)]
    [Finite H] [Fintype ↥(leaders (axisAt s f))]
    (A : Named H I) [∀ i, Finite (A.E i)] {t : ℕ}

local notation "d₁" => retained s f a

theorem halve_named (main : CFSG) (hp : Small (sectionBits r) P)
    (ho : ∀ i, Surjective (f i)) (h : Gap A q.ker t)
    (ht : 64 * Named.orderRate ≤ t)
    {B : Type} [Group B] (v : ∀ j, B →* (d₁ j).tag.pair.position) :
    2 * (naturalNamed d₁ v).squareCost ≤ A.squareCost := by
  have hc := contracted s f q A main ho hp h (C := 128)
    (fun j => (d₁ j).weight) (fun j => (d₁ j).matrix)
  rw [named_charge]
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (4*t))
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

