module

public import GITheory.Group.Height.Powers
public import GITheory.Group.Services.Chief

@[expose] public section

/-!
# Length and price in normal intervals

The images under the ambient quotient map realize the appropriate
normal sections. The same conventions apply to chief factors and to
intervals produced by later quotients.
-/

namespace GI.Height

open Subgroup ChiefStep

universe u

variable {G : Type u} [Group G] {A B : Subgroup G} [A.Normal]

noncomputable def intervalKernel (h : A ≤ B) :
    ((QuotientGroup.mk' A).subgroupMap B).ker ≃* A :=
  (MulEquiv.subgroupCongr (show ((QuotientGroup.mk' A).subgroupMap B).ker =
      A.subgroupOf B by
    ext x
    rw [mem_subgroupOf,← QuotientGroup.eq_one_iff x.val,MonoidHom.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩)).trans
      (subgroupOfEquivOfLe h)

variable [Finite G]

theorem volume.interval (h : A ≤ B) :
    volume B = volume A + volume (sectionGroup A B) := by
  rw [surjection _ ((QuotientGroup.mk' A).subgroupMap_surjective B),congr (intervalKernel h)]

theorem peak.interval (h : A ≤ B) :
    peak B = max (peak A) (peak (sectionGroup A B)) := by
  rw [surjection _ ((QuotientGroup.mk' A).subgroupMap_surjective B),congr (intervalKernel h)]

theorem peak.normal (h : A ≤ B) : peak A ≤ peak B :=
  (le_max_left _ _).trans (interval h).ge

theorem peak.interval_top [B.Normal] (h : A ≤ B) :
    peak (G ⧸ A) = max (peak (sectionGroup A B)) (peak (G ⧸ B)) := by
  have := section_normal (B := A) (U := B)
  rw [quotient (sectionGroup A B), congr (QuotientGroup.quotientQuotientEquivQuotient A B h)]

theorem volume.interval_top [B.Normal] (h : A ≤ B) :
    volume (G ⧸ A) = volume (sectionGroup A B) + volume (G ⧸ B) := by
  have := section_normal (B := A) (U := B)
  rw [quotient (sectionGroup A B), congr (QuotientGroup.quotientQuotientEquivQuotient A B h)]

theorem exists_chief_below [B.Normal] (h : B ≠ ⊥) :
    ∃ A : Subgroup G, ∃ _ : A.Normal, ChiefStep A B := by
  obtain ⟨c⟩ := ChiefSeries.exists_for B
  cases c with
  | bot => contradiction
  | step _ h => exact ⟨_,_,h⟩

end GI.Height


