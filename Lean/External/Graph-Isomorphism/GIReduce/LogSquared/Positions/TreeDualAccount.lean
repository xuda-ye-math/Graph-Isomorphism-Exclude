module

public import GIReduce.LogSquared.Positions.TreeDualRealize

@[expose] public section

/-!
# Both images and their charges on the same original action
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

variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V)) (E : Subgroup G) [E.Normal]

variable [Finite V] [Finite G] [IsSemisimpleModule (Family.algebra σ) V]
    {I : Type} [Fintype I] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)] [∀ i, Finite (T i)]
    {p : E →* ∀ i, T i} {r : ℕ} [Group.IsPerfect E] [Finite F]
local notation "τ" => σ.comp E.subtype

open GI.LogSquared.Models
variable {p₀ : ℕ} [CharP F p₀] {n : I → ℕ} (C : ∀ i, NaturalCover (T i) p₀ (n i))

include C in
theorem account_exists (main : CFSG) (hi : Function.Injective σ)
    (ho : Function.Surjective p) (hz : p.ker ≤ center E)
    (hs : Small (sectionBits r) (G ⧸ E)) (hl : ∀ i, 2^(sectionBits r) < Nat.card (T i))
    (hr : 0 < r) (hw : inheritedWidth F V ≤ r) :
    ∃ (s : Site G (quiet σ E).range T (sectionBits r))
      (a : Account p₀ r (inheritedWidth F V) s),
      s.E = E ∧ s.K = innerPreimage σ E ∧ s.passive = (quiet σ E).rangeRestrict ∧
      (∀ x : E, ∃ y : s.K, y.val = x.val ∧ s.p (s.read y) = p x) ∧
      a.fixedWidth = inheritedWidth F (stationary τ) ∧
      (∀ i, (a.piece i).F = F) ∧
      (∀ i, (⟨(a.piece i).n,(a.piece i).tag.pair.model⟩ : Σ m, NaturalCover (T i) p₀ m) =
        ⟨n i,C i⟩) := by
  obtain ⟨s,he,hk,hq,hy⟩ := site_exists σ E hi p ho hz hs hl
  obtain ⟨d,hd,_,hf,hc⟩ := pieces_exist σ E C hi ho hz hl hw
  obtain ⟨_,ht,_,_,_,h₀,h₁⟩ := disjoint_cost σ E main hi ho hz hs hl hr hw
  have hm : inheritedWidth F (moving τ) ≤ inheritedWidth F V :=
    (Nat.le_add_left _ _).trans ht.le
  have hcost : r.sqrt * Nat.clog 2 (s.K.index * Nat.card (center s.E)) ≤
      changeRate * inheritedWidth F V := by
    rw [hk,he,changeRate,mul_assoc]
    exact h₁.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm))
  have hperfect : Group.IsPerfect s.E := by rw [he]; infer_instance
  exact ⟨s,⟨hperfect,_,d,hd,h₀,hcost⟩,he,hk,hq,hy,rfl,hf,hc⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

