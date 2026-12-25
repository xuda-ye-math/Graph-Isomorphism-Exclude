module

public import GIReduce.LogSquared.Positions.TreeDualJoin

@[expose] public section

/-!
# The order of a small completely reducible image without a Jordan index assumption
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

variable [Finite F] [Finite V] [IsSemisimpleModule (Family.algebra σ) V]
    {u c z : ℕ}

theorem order (bound : Simple.OuterOrder.{0} c)
    (hs : Small (u^2) G) (hd : finrank F V ≤ 2^z) :
    Nat.card σ.range ≤ Nat.card V^(z + primitiveRate c u) := by
  let _ : Module.Finite F V := Module.Finite.of_finite
  let k := z + primitiveRate c u
  have hp : ∀ W : Submodule (Family.algebra σ) V, IsAtom W →
      (onPart σ W).ker.index ≤ Nat.card W^k := by
    intro W hw
    rw [index_ker]
    exact irreducible_image bound (onPart σ W) (simple_part σ W hw) hs
      ((W.restrictScalars F).finrank_le.trans hd)
  have he : (onPart σ ⊤).ker = σ.ker := by
    ext g
    rw [fixes_iff,MonoidHom.mem_ker]
    exact ⟨fun h => LinearEquiv.ext (fun x => h x Submodule.mem_top),
      fun h x _ => by rw [h]; rfl⟩
  rw [← index_ker,← he,← Nat.card_congr
    (Submodule.topEquiv : (⊤ : Submodule (Family.algebra σ) V) ≃ₗ[Family.algebra σ] V).toEquiv]
  apply extend_atoms σ (fun W => (onPart σ W).ker.index ≤ Nat.card W ^ k)
  · have hz : (onPart σ ⊥).ker = ⊤ := by
      apply top_unique
      intro g _
      exact (fixes_iff σ _ g).mpr fun x hx => by rw [show x = 0 from hx,map_zero]
    rw [hz,index_top]
    exact Nat.one_le_pow _ _ Nat.card_pos
  intro X Y hx hy h
  rw [joint_kernel,card_join σ h,mul_pow]
  exact index_inf_le.trans (Nat.mul_le_mul hx (hp Y hy))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

