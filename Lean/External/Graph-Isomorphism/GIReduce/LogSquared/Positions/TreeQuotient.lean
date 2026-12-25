module

public import GIReduce.LogSquared.Positions.TreeFiber

@[expose] public section

/-!
# The residual permutation and field action factors through a section of the original quotient
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch

open Discrepancy GI.Abelian.Preliminary

variable {A S T : Type} [Group A] [Group S] [Group T] (K : Subgroup S)
    (f : A →* S) (π : A →* T) (hπ : Function.Surjective π)

def residual := (K.comap f).map π

variable [K.Normal]

include hπ in
theorem residual_normal : (residual K f π).Normal :=
  Subgroup.Normal.map inferInstance π hπ

def restrictionMap := (QuotientGroup.mk' K).comp f

variable [hr : (residual K f π).Normal]

def sectionMap : (restrictionMap K f).range →* (T ⧸ residual K f π) :=
  chartDenote ((QuotientGroup.mk' _).comp π) _ (by
    intro g hg
    change QuotientGroup.mk' K (f g) = 1 at hg
    exact (QuotientGroup.eq_one_iff _).mpr ⟨g,(QuotientGroup.eq_one_iff (f g)).mp hg,rfl⟩)

include hπ in
theorem section_onto : Function.Surjective (sectionMap K f π) := by
  intro z
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective _ z
  obtain ⟨g,rfl⟩ := hπ y
  exact ⟨(restrictionMap K f).rangeRestrict g,chartDenote_apply _ _ _ _⟩

include hπ in
theorem residual_bounds [Finite S] {b : ℕ} (hp : Periods (S ⧸ K) b) :
    Nat.card (T ⧸ residual K f π) ≤ Nat.card (S ⧸ K) ∧ Periods (T ⧸ residual K f π) b := by
  have ho := section_onto K f π hπ
  refine ⟨(Nat.card_le_card_of_surjective _ ho).trans (Subgroup.card_le_card_group _),?_⟩
  intro z
  obtain ⟨a,rfl⟩ := ho z
  obtain ⟨n,hn,hl,he⟩ := hp a.val
  have ha : a^n = 1 := Subtype.ext he
  exact ⟨n,hn,hl,by rw [← map_pow,ha,map_one]⟩

end Batch

end Mixed
end GI.LogSquared.Positions
end

