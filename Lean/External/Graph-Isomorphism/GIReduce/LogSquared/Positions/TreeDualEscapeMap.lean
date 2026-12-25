module

public import GIReduce.LogSquared.Positions.TreeDualEscape

@[expose] public section

/-!
# Transport disjoint invariant subspaces into a direct summand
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

open Module Function
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V))

variable {W : Type} [AddCommGroup W] [Module F W] (ρ : G →* (W ≃ₗ[F] W))

theorem escape_map (h : Escapes σ) (e : V →ₗ[F] W) (hi : Injective e)
    (he : ∀ g x, ρ g (e x) = e (σ g x)) (U : Submodule F W)
    (hu : StableSpace ρ U) (hn : ∃ x, e x ∉ U) :
    ∃ Y : Submodule F W, StableSpace ρ Y ∧ Y ≠ ⊥ ∧ Disjoint Y U := by
  have hc : StableSpace σ (U.comap e) := by
    intro g x hx
    change e (σ g x) ∈ U
    rw [← he]
    exact hu g _ hx
  obtain ⟨x,hx⟩ := hn
  obtain ⟨Z,hz,hb,hd⟩ := h _ hc (fun ht => hx (show x ∈ U.comap e by
    rw [ht]; exact Submodule.mem_top))
  refine ⟨Z.map e,?_,?_,?_⟩
  · rintro g _ ⟨a,ha,rfl⟩
    exact ⟨_,hz g a ha,(he g a).symm⟩
  · exact fun hm => hb (Submodule.map_injective_of_injective hi
      (hm.trans (Submodule.map_bot e).symm))
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨a,ha,rfl⟩ hy
  rw [Submodule.disjoint_def.mp hd a ha hy,map_zero]

def direct : G →* ((V × W) ≃ₗ[F] (V × W)) where
  toFun g := (σ g).prodCongr (ρ g)
  map_one' := by rw [map_one,map_one]; rfl
  map_mul' g h := by rw [map_mul,map_mul]; rfl

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

