module

public import GIReduce.LogSquared.Positions.TreeDualImageTranslate

@[expose] public section

/-!
# A uniform bound independent of the actual residual index and kernel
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

def levelLimit (r W : ℕ) := 2 ^ (((4*changeRate+3072)*W) / r.sqrt)

variable (hr : 0 < r.sqrt)

include hr o hw hz in
theorem Outcome.level_limit :
    (R).index * M₀^3 ≤ levelLimit r W := by
  refine (level_factor s f q x d).trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)
  apply (Nat.le_div_iff_mul_le hr).mpr
  rw [Nat.mul_comm]
  exact Outcome.level_bound s f q a x d A o hw hz

include hr o hw in
theorem Outcome.gate_limit : (R).index ≤ levelLimit r W := by
  refine (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) ?_)
  apply (Nat.le_div_iff_mul_le hr).mpr
  rw [Nat.mul_comm]
  exact o.2.2.2.2.2.1.trans (Nat.mul_le_mul (by omega) hw)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

