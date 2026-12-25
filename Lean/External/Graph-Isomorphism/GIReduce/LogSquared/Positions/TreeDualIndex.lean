module

public import GIReduce.LogSquared.Positions.TreeDualOuter

@[expose] public section

/-!
# The index of the inner action preimage by normalizer conjugation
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

variable {H G : Type} [Group H] [Group G] [Finite H]

theorem normalizer_order (L : Subgroup H) :
    Nat.card (normalizer (L : Set H)) ≤ Nat.card (centralizer (L : Set H)) * Nat.card (MulAut L) := by
  let q := L.normalizerMonoidHom
  have hk : Nat.card q.ker ≤ Nat.card (centralizer (L : Set H)) := by
    rw [show q.ker = _ from normalizerMonoidHom_ker L]
    exact Nat.card_le_card_of_injective (fun x => ⟨x.val.val,x.property⟩)
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : centralizer (L : Set H) => x.val) h)))
  rw [← q.ker.card_mul_index,index_ker]
  exact Nat.mul_le_mul hk q.range.card_le_card_group

theorem inner_index [Finite G] (E : Subgroup G) [E.Normal] (ρ : G →* H)
    (hi : Function.Injective (ρ.domRestrict E)) {a : ℕ}
    (ha : Nat.card (MulAut E) ≤ a * Nat.card E) :
    ((E.map ρ).comap ρ).index ≤ Nat.card (centralizer (E.map ρ : Set H)) * a := by
  have hn : ρ.range ≤ normalizer (E.map ρ : Set H) := by
    apply le_normalizer_iff.mpr
    rintro _ ⟨g,rfl⟩ _ ⟨x,hx,rfl⟩
    rw [← map_inv,← map_mul,← map_mul]
    exact mem_map_of_mem ρ (Subgroup.Normal.conj_mem (H := E) x hx g)
  let e : E ≃* E.map ρ := (MonoidHom.ofInjective hi).trans
    (MulEquiv.subgroupCongr (MonoidHom.domRestrict_range E ρ))
  have ht : Nat.card (MulAut (E.map ρ)) ≤ a * Nat.card (E.map ρ) := by
    rw [← Nat.card_congr (MulAut.congr e).toEquiv,← Nat.card_congr e.toEquiv]
    exact ha
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card (E.map ρ) from Nat.card_pos)
  have hc := (E.map ρ).relIndex_mul_card ρ.range
  rw [inf_eq_left.mpr (map_le_range ρ E)] at hc
  rw [index_comap,hc,Nat.mul_assoc]
  exact (card_le_of_le hn).trans ((normalizer_order _).trans (Nat.mul_le_mul_left _ ht))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

