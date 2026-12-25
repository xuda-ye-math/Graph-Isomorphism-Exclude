module

public import GIReduce.LogSquared.Positions.TreePassiveRoundResidualLists
public import GIReduce.LogSquared.Positions.TreePassiveRoundAlpha
public import GIReduce.LogSquared.Positions.TreePassiveRoundFactorLists

@[expose] public section

/-!
# Determine a stopping bound from the simple table before enumerating the lift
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

variable [∀ i, Group.IsPerfect (T i)] (hp : Surjective π)
    {p k : ℕ} {w : I → ℕ} (models : ∀ i, NaturalCover (T i) p (w i))
    (kernel : ∀ i, Nat.card (imageRead π (Fintype.card X^2) i).ker ≤
      Nat.card (models i).field ^ ((models i).dimension*k))
open GI.Faithful.Enumeration

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (T i)] [DecidableEq B] [DecidableEq X] in
include kernel hp in
theorem imageStop (i : I) :
    Nat.card (liftImage π depthX i) ≤ Nat.card (T i) ^ (64*k+1) := by
  have hn := (models i).sizes.dimension
  have hl : Nat.card (imageRead π depthX i).ker ≤ (Nat.card (T i)^64)^k := by
    apply le_trans _ (Nat.pow_le_pow_left (models i).sizes.matrices k)
    rw [← pow_mul (Nat.card (models i).field)]
    exact (kernel i).trans (Nat.pow_le_pow_right Nat.card_pos
      (Nat.mul_le_mul_right k (Nat.le_mul_of_pos_left _ (by omega))))
  rw [← (imageRead π depthX i).ker.card_mul_index,index_ker,
    MonoidHom.range_eq_top.mpr (image_onto π hp depthX i),
    Nat.card_congr (topEquiv.toEquiv),pow_succ (Nat.card (T i)) (64*k),pow_mul]
  exact Nat.mul_le_mul_right _ hl

def imageFuel (i : I) (k : ℕ) := (tabs i).rows.length ^ (64*k+1)

omit [Fintype I] [DecidableEq I] [DecidableEq B] [DecidableEq X] in
include kernel hp in
theorem imageFuel_bounds (i : I) :
    Nat.card (liftImage π depthX i) ≤ imageFuel tabs i k := by
  let _ := Fintype.ofList (tabs i).rows (tabs i).all
  rw [imageFuel,(tabs i).length]
  exact imageStop (X := X) π hp models kernel i

end Passive

end Mixed
end GI.LogSquared.Positions
end

