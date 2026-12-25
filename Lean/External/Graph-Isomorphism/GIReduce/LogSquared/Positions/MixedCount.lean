module

public import GIReduce.LogSquared.Positions.MixedScan

@[expose] public section

/-!
# The number of terminal subgroups computed in one mixed scan
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

variable {G X I : Type} [Group G] [DecidableEq X] [Fintype I]
    (A : Named G I) [∀ i, Finite (A.E i)]
    (xs : List X) (B : A.Catalogue) {r : ℕ} (s : ℕ)

theorem schedule_size (hr : 3 ≤ r) (hw : ∀ i, A.width i ≤ r) (hk : Fintype.card I ≤ 2^r) :
    (schedule A xs B r s).length ≤ 2^(xs.length+12*r^2) := by
  rw [schedule,List.length_product,pow_add]
  refine Nat.mul_le_mul (candidates_length _ _) ((B.size hw hk _).trans ?_)
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ (3*r)*(4*r) := Nat.mul_le_mul_right _ (by omega)
    _ = 12*r^2 := by ring

end Mixed
end GI.LogSquared.Positions
end

