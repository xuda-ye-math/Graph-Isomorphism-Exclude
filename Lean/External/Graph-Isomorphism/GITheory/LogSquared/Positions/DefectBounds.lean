module

public import GITheory.LogSquared.Positions.DefectBatch

@[expose] public section

/-!
# Two independent bounds on the same quotient by the corrected kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module
namespace Discrepancy
variable {F V H : Type} [Field F] [AddCommGroup V] [Module F V] [Group H]
    (ρ : ProjectiveRight F H V)

variable {I R : Type} [Group R] {G : I → Type} [∀ i, Group (G i)]
    (f : ∀ i, H →* G i) (passive : H →* R) (B : Finset I)

variable {f passive} (hj : Joint f passive)

def batchKernel := corrected ρ (inside f B) (outside f passive B) (joint B hj)

theorem batch_iff (d : H) :
    d ∈ batchKernel ρ B hj ↔ inside f B d = 1 ∧
      ∀ k, outside f passive B k = 1 → Exact ρ d k :=
  corrected_iff _ _ _ _ d

instance batch_normal : (batchKernel ρ B hj).Normal :=
  corrected_normal _ _ _ _

theorem bounds [Finite H] [∀ i, Finite (G i)] (u b : I → ℕ)
    (hu : ∀ i ∈ B, Nat.card (G i) ≤ 2^u i)
    (hb : ∀ i ∈ B, Periods (G i) (2^b i)) :
    Nat.card (H ⧸ batchKernel ρ B hj) ≤ 2^(2 * ∑ i ∈ B, u i) ∧
    Periods (H ⧸ batchKernel ρ B hj) (2^(2 * ∑ i ∈ B, b i)) := by
  rw [← Subgroup.index_eq_card,Nat.mul_comm 2,pow_mul,Nat.mul_comm 2 (∑ i ∈ B, b i),
    pow_mul 2 (∑ i ∈ B, b i)]
  exact ⟨(corrected_index ρ _ _ (joint B hj)).trans
    (Nat.pow_le_pow_left (image_size B u hu) 2),
    corrected_periods ρ _ _ (joint B hj) (image_periods B b hb)⟩

end Discrepancy
end GI.LogSquared.Positions
end

