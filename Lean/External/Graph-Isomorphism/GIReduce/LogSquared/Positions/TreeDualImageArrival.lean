module

public import GIReduce.LogSquared.Positions.TreeDualImageInherited

@[expose] public section

/-!
# The transition halves the second weight while retaining all passive widths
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
    {G : I → Type} [∀ i, Group (G i)] (fixed : I → PassiveFactor p r)
    {J : I → Type} {T : ∀ i, J i → Type} [∀ i j, Group (T i j)]
    (s : ∀ i, Site (G i) (fixed i).G (T i) (sectionBits r)) (f : ∀ i, H →* G i)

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

variable [Fact p.Prime] {Z O : Type} {B₀ : O → PassiveFactor p r}
    (data : PassiveData P Z B₀) [Fintype O]
    (he : ∀ i, passiveWidth (fixed i) = (a i).fixedWidth)
    (hall : (∑ i, passiveWidth (B₀ i)) + (∑ i, w i) ≤ W)
    (ht : 64 * Named.orderRate ≤ t)

omit [Fact p.Prime] in
include o ht in
theorem Outcome.half : (∑ j, (d₁ j).weight) ≤ A.squareCost / 2 := by
  have h := o.2.2.2.2.2.2.2.2.1
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (4*t))
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right 2 h).trans (by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega))

include o ht he hall data in
theorem arrival {m : ℕ} {α : Type}
    (j : Cyclic (ZMod p) (nextGroup d₁ ↥(allPassive s f q).range) m α) :
    Inherited d₁ j W (A.squareCost / 2) (Sum.elim B₀ fixed) :=
  child_inherited (nextPassive data fixed s f q) d₁ j
    ((next_width fixed s f a he).trans hall)
    (Outcome.half fixed s f q a x d A o ht)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

