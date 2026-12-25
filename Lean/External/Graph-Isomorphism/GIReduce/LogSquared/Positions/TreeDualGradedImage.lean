module

public import GIReduce.LogSquared.Positions.TreeDualCore

@[expose] public section

/-!
# Preserve the inherited field width and calculate the primary radical of the image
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

variable {p : ℕ} (a : Graded σ p)

theorem Graded.faithful_semisimple :
    IsSemisimpleModule (Family.algebra a.τ.range.subtype) a.W := by
  have := escapes_semisimple a.τ a.decomposed
  exact range_semisimple a.τ

theorem Graded.width : inheritedWidth F a.W = inheritedWidth F V :=
  congrArg (· * Nat.clog 2 (Nat.card F)) a.dimension

variable [Fact p.Prime] [Finite G]

theorem Graded.stripped (hz : σ.ker ≤ center G) :
    Nonempty (Stripped a.τ.rangeRestrict p (Nat.card σ.ker)) := by
  apply strip_exists a.τ.rangeRestrict σ a.τ.rangeRestrict_surjective _ hz
  rw [MonoidHom.ker_rangeRestrict]
  exact Graded.primary_image σ a

variable [CharP F p] [Finite F]

omit [Finite G] in
theorem Graded.maximal (N : Subgroup G) [N.Normal]
    (h : IsPGroup p (N.map σ)) : N ≤ a.τ.ker := by
  let u := σ.subgroupMap N
  let v := a.τ.subgroupMap N
  have hk : u.ker ≤ v.ker := by
    intro x hx
    exact MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp (a.factors
      (MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))))))
  obtain ⟨t,ht,_⟩ := Simple.descend_range u v (a.τ.subgroupMap_surjective N) hk
  have hp := (h.to_subgroup u.range).of_surjective t ht
  intro x hx
  let Y := N.map a.τ.rangeRestrict
  have hY : Y.Normal := Subgroup.Normal.map inferInstance _ a.τ.rangeRestrict_surjective
  have hu : IsPGroup p Y := by
    rintro ⟨_,y,hy,rfl⟩
    obtain ⟨j,hj⟩ := hp ⟨_,mem_map_of_mem a.τ hy⟩
    exact ⟨j,Subtype.ext (Subtype.ext (congrArg (fun x : N.map a.τ => x.val) hj))⟩
  have := Graded.faithful_semisimple σ a
  exact no_primary a.τ.range.subtype Y hu (mem_map_of_mem a.τ.rangeRestrict hx)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

