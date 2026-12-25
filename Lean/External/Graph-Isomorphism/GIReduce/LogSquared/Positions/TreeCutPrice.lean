module

public import GIReduce.LogSquared.Positions.TreeCutDimensions

@[expose] public section

/-!
# Preserving the sum of the three prime-dimension charges
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Blocks.Sections
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (U : Blocks.Sections.Cover F F G V) {B X Y : Submodule F V} (hb : U.Stable B)


variable [FiniteDimensional F V]

def charge (e : ℕ) (X : Submodule F V) := e * (finrank F X * finrank F V)

theorem sum_le (e a b m l : ℕ) :
    e * (a * m) + e * (b * l) + e * (a * (l - b)) ≤ e * ((a + b) * (m + l)) := by
  calc
    _ ≤ e * (a * m) + e * (b * l) + e * (a * l) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) _
    _ ≤ e * (a * m) + e * (b * l) + e * (a * l) + e * (b * m) := Nat.le_add_right ..
    _ = _ := by ring

theorem split_charge (e : ℕ) (X B : Submodule F V) :
    charge e (X.map B.mkQ) + charge e (slice X B) +
      e * (finrank F (X.map B.mkQ) * (finrank F B - finrank F (X ⊓ B : Submodule F V))) ≤
      charge e X := by
  have h := sum_le e (finrank F (X.map B.mkQ)) (finrank F (X ⊓ B : Submodule F V))
    (finrank F (V ⧸ B)) (finrank F B)
  rw [rank_split,B.finrank_quotient_add_finrank] at h
  unfold charge
  rw [slice_rank]
  exact h

end Cut

end Mixed
end GI.LogSquared.Positions
end

