module

public import GITheory.LogSquared.Positions.Conditions

@[expose] public section

/-!
# Exact local cost of the smallest pair of tests
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Movement
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G)

theorem smallest : Y ≤ tested ρ (differences ρ Y) (fixed ρ Y).dualAnnihilator := by
  rw [test_iff,Subspace.dualAnnihilator_dualCoannihilator_eq]
  exact ⟨le_rfl,le_rfl⟩

theorem bound [FiniteDimensional E V] {U : Submodule E V} {B : Submodule E (Dual E V)}
    (h : Y ≤ tested ρ U B) : amount ρ Y ≤ finrank E U + finrank E B := by
  obtain ⟨hu,hb⟩ := (test_iff ρ Y U B).mp h
  apply Nat.add_le_add (Submodule.finrank_mono hu)
  have hc := Submodule.finrank_mono hb
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (fixed ρ Y)
  have he := Subspace.finrank_add_finrank_dualCoannihilator_eq B
  omega

theorem fixes_span (s : Set V) (g : G) :
    g ∈ pointwise ρ (Submodule.span E s) ↔ ∀ v ∈ s, ρ.act g v = v := by
  constructor
  · exact fun h v hv => h v (Submodule.subset_span hv)
  intro h
  have he : Submodule.span E s ≤ LinearMap.ker (ρ.act g - LinearMap.id) := by
    apply Submodule.span_le.mpr
    exact fun v hv => sub_eq_zero.mpr (h v hv)
  exact fun v hv => sub_eq_zero.mp (he hv)

end Movement

end GI.LogSquared.Positions
end

