module

public import GIReduce.LogSquared.Positions.TreeDualStable

@[expose] public section

/-!
# Sum the simple image costs on disjoint submodules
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
    (σ : G →* (V ≃ₗ[F] V))
open Module

variable {W U : Submodule (Family.algebra σ) V}

theorem joint_kernel :
    (onPart σ (W ⊔ U)).ker = (onPart σ W).ker ⊓ (onPart σ U).ker := by
  ext g
  rw [mem_inf,fixes_iff,fixes_iff,fixes_iff]
  refine ⟨fun h => ⟨fun _ hx => h _ (Submodule.mem_sup_left hx),
    fun _ hx => h _ (Submodule.mem_sup_right hx)⟩,?_⟩
  intro h x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,h.1 _ hy,h.2 _ hz]

variable [Finite F] [Finite V]

omit [Finite F] in
theorem card_join (hd : Disjoint W U) :
    Nat.card (↥(W ⊔ U)) = Nat.card W * Nat.card U := by
  let _ : Module.Finite F V := Module.Finite.of_finite
  have hf := (W.restrictScalars F).finrank_sup_add_finrank_inf_eq (U.restrictScalars F)
  rw [← Submodule.restrictScalars_sup,← Submodule.restrictScalars_inf,hd.eq_bot,
    Submodule.restrictScalars_bot,finrank_bot,Nat.add_zero] at hf
  change Nat.card ((W ⊔ U).restrictScalars F) =
    Nat.card (W.restrictScalars F) * Nat.card (U.restrictScalars F)
  rw [natCard_eq_pow_finrank (K := F) (V := ↥((W ⊔ U).restrictScalars F)),
    natCard_eq_pow_finrank (K := F) (V := ↥(W.restrictScalars F)),
    natCard_eq_pow_finrank (K := F) (V := ↥(U.restrictScalars F)),hf,pow_add]

omit [Finite F] in
theorem extend_atoms [IsSemisimpleModule (Family.algebra σ) V]
    (P : Submodule (Family.algebra σ) V → Prop) (hb : P ⊥)
    (step : ∀ X Y, P X → IsAtom Y → Disjoint X Y → P (X ⊔ Y)) : P ⊤ := by
  obtain ⟨X,hX⟩ := (Set.toFinite {W | P W}).exists_maximal ⟨⊥,hb⟩
  by_cases ht : X = ⊤
  · exact ht ▸ (show P X from hX.prop)
  obtain ⟨D,hD⟩ := exists_isCompl X
  have hn : D ≠ ⊥ := by
    intro he
    exact ht (by simpa [he] using hD.sup_eq_top)
  obtain ⟨Y,ha,hle⟩ := (IsAtomic.eq_bot_or_exists_atom_le D).resolve_left hn
  have hd := hD.disjoint.mono_right hle
  have he : X ⊔ Y ≤ X := hX.2 (step X Y hX.prop ha hd) le_sup_left
  exact (ha.1 (bot_unique ((le_inf (le_sup_right.trans he) le_rfl).trans hd.eq_bot.le))).elim

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

