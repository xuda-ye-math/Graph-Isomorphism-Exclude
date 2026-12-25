module

public import GIReduce.Bound.LogSquared.Factors.Single

@[expose] public section

/-!
# Selecting a normal piece on a primitive image without an order test
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Factors
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

namespace FirstLayer
open GI.Service GI.ChiefStep
variable (hp : ρ.Primitive)

def cover : Projection d s n H ρ.toPerm.range where
  base := D.base
  degree := D.length
  target := ρ.toPerm.range.subtype
  faithful := ρ.toPerm.range.subtype_injective
  project := ρ.toPerm.rangeRestrict
  onto := ρ.toPerm.rangeRestrict_surjective

def points : Service.Domain ρ.toPerm.range (Fin n) where
  ρ := RightAction.ofPerm ρ.toPerm.range.subtype
  faithful := by rw [RightAction.toPerm_ofPerm]; exact ρ.toPerm.range.subtype_injective
  points := List.finRange n
  covers := List.mem_finRange
  nodup := List.nodup_finRange n

include hp in
theorem nontrivial : Nontrivial ρ.toPerm.range := by
  obtain ⟨i,j,hij⟩ := hp.nontrivial.exists_pair_ne
  obtain ⟨g,hg⟩ := hp.range.transitive i j
  refine ⟨g,1,fun h => hij ?_⟩
  rw [h,RightAction.act_one] at hg
  exact hg

def piece : Service.Piece ρ.toPerm.range (Fintype.card (Fin n)) :=
  letI := nontrivial ρ hp
  let q := ρ.toPerm.rangeRestrict
  (points ρ).piece (D.base.gens.map q) (by
    rw [listGroup_map,D.base.generated,Subgroup.map_top_of_surjective _
      ρ.toPerm.rangeRestrict_surjective])

abbrev upper := (piece D ρ hp).sub.comap (cover D ρ).project

theorem on_rows : (ρ.comap (upper D ρ hp).subtype).Transitive := by
  have ht := hp.range.normal_transitive (points ρ).faithful _ (piece D ρ hp).ne
  intro i j
  obtain ⟨z,hz⟩ := ht i j
  obtain ⟨g,hg⟩ := (cover D ρ).onto z.val
  refine ⟨⟨g,show (cover D ρ).project g ∈ (piece D ρ hp).sub from hg.symm ▸ z.property⟩,?_⟩
  have he := congrArg (fun p : ρ.toPerm.range => p.val⁻¹ i) hg
  exact (ρ.inv_toPerm_apply g i).symm.trans (he.trans hz)

end FirstLayer

end GI.LogSquared.Wide.Factors
end
