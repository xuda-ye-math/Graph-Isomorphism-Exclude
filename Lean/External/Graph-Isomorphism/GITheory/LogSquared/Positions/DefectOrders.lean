module

public import GITheory.LogSquared.Positions.DefectProjection

@[expose] public section

/-!
# A separate square bound for element orders in the corrected quotient
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module
namespace Discrepancy
variable {F V H : Type} [Field F] [AddCommGroup V] [Module F V] [Group H]
    (ρ : ProjectiveRight F H V)

variable {P Q : Type} [Group P] [Group Q]
    (π : H →* P) (σ : H →* Q) (hi : Function.Injective (π.prod σ))

def Periods (P : Type) [Group P] (b : ℕ) : Prop :=
  ∀ x : P, ∃ n : ℕ, 0 < n ∧ n ≤ b ∧ x ^ n = 1

theorem corrected_power [Finite H] {b : ℕ} (hb : Periods P b) (x : H) :
    ∃ n : ℕ, 0 < n ∧ n ≤ b^2 ∧ x^n ∈ corrected ρ π σ hi := by
  obtain ⟨a,ha,hl,he⟩ := hb (π x)
  let d : π.ker := ⟨x^a,MonoidHom.mem_ker.mpr ((map_pow π x a).trans he)⟩
  obtain ⟨k,hk⟩ := (defect ρ _ _ (separate π σ hi)).power d
  let f := π.comp σ.ker.subtype
  obtain ⟨c,hc,hc',he'⟩ := hb (f k)
  have hx : k^c = 1 :=
    injective π σ hi ((map_pow f k c).trans (he'.trans (map_one f).symm))
  exact ⟨a*c,Nat.mul_pos ha hc,by rw [sq]; exact Nat.mul_le_mul hl hc',
    d^c,hk c hx,(pow_mul x a c).symm⟩

theorem corrected_periods [Finite H] {b : ℕ} (hb : Periods P b) :
    let := corrected_normal ρ π σ hi
    Periods (H ⧸ corrected ρ π σ hi) (b^2) := by
  intro hN z
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (corrected ρ π σ hi) z
  obtain ⟨n,hn,hl,hm⟩ := corrected_power ρ π σ hi hb x
  exact ⟨n,hn,hl,by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hm⟩

end Discrepancy
end GI.LogSquared.Positions
end

