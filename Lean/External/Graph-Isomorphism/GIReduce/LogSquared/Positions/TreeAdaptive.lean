module

public import GIReduce.LogSquared.Positions.TreeQuotient

@[expose] public section

/-!
# Restriction of both quotient bounds to arbitrary adaptive subgroups
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch

open Discrepancy

variable {S T : Type} [Group S] [Group T] (K : Subgroup S) [K.Normal]
    (f : T →* S)

theorem restricted_bounds [Finite S] {b : ℕ} (hp : Periods (S ⧸ K) b) :
    Nat.card (T ⧸ K.comap f) ≤ Nat.card (S ⧸ K) ∧ Periods (T ⧸ K.comap f) b := by
  let idT := MonoidHom.id T
  have h : residual K f idT = K.comap f := Subgroup.map_id _
  let _ := residual_normal K f idT Function.surjective_id
  have he := residual_bounds K f idT Function.surjective_id hp
  refine ⟨by simpa only [h] using he.1,?_⟩
  intro z
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ z
  obtain ⟨n,hn,hl,hx⟩ := hp (QuotientGroup.mk' K (f x))
  rw [← map_pow,← map_pow] at hx
  refine ⟨n,hn,hl,?_⟩
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (show f (x^n) ∈ K from
    (QuotientGroup.eq_one_iff _).mp hx)

variable {A : Type} [Group A] (π : T →* A) (hπ : Function.Surjective π)

include hπ in
theorem adaptive_bounds [Finite S] [Finite A] {b : ℕ}
    (hp : Periods (S ⧸ K) b) (L : Subgroup A) :
    let := residual_normal K f π hπ
    Nat.card (L ⧸ (residual K f π).subgroupOf L) ≤ Nat.card (S ⧸ K) ∧
      Periods (L ⧸ (residual K f π).subgroupOf L) b := by
  intro hN
  obtain ⟨ho,he⟩ := residual_bounds K f π hπ hp
  obtain ⟨ha,hb⟩ := restricted_bounds (residual K f π) L.subtype he
  exact ⟨ha.trans ho,hb⟩

end Batch

end Mixed
end GI.LogSquared.Positions
end

