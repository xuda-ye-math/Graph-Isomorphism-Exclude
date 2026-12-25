module

public import GIReduce.LogSquared.Positions.TreeDualImageApplied

@[expose] public section

/-!
# Amortize the coset index and the cubic kernel loss together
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

variable [Fintype I]
    {X : I → Type} [∀ i, Group (X i)] (x : ∀ i, H →* X i)
    {z : I → ℕ} {g : ∀ i, X i →* G i} (d : ∀ i, Stripped (g i) p (z i))
local notation "N" => MonoidHom.ker (jointRead s f q)
local notation "D" => MonoidHom.ker (strippedRead s f q x d)

variable [Fintype ↥(leaders (axisAt s f))]
    (A : Named H I) {t : ℕ}
local notation "d₁" => retained s f a


local notation "M₀" => centralMass s f q x d
variable (o : Outcome s f q a x d A t) {W : ℕ}
    (hw : (∑ i, w i) ≤ W)
    (hz : r.sqrt * (∑ i, Nat.clog 2 (z i)) ≤ 1024 * W)

def levelExponent : ℕ := Nat.clog 2 (R).index + Nat.clog 2 M₀ * 3

omit [∀ i, Fintype (J i)] [Fintype I] [Fintype ↥(leaders (axisAt s f))] in
theorem level_factor : (R).index * M₀^3 ≤ 2^(levelExponent s f q x d) := by
  rw [levelExponent,pow_add,pow_mul]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

include o hw hz in
theorem Outcome.level_bound :
    r.sqrt * levelExponent s f q x d ≤ (4*changeRate+3072)*W := by
  have h₁ := o.2.2.2.2.2.1.trans (Nat.mul_le_mul_left changeRate hw)
  have h₂ : r.sqrt * Nat.clog 2 M₀ ≤ 1024*W + changeRate*W :=
    o.2.2.2.2.2.2.1.trans (Nat.add_le_add hz (Nat.mul_le_mul_left changeRate hw))
  rw [levelExponent,Nat.mul_add,← Nat.mul_assoc r.sqrt _ 3]
  refine (Nat.add_le_add h₁ (Nat.mul_le_mul_right 3 h₂)).trans ?_
  exact le_of_eq (by ring)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

