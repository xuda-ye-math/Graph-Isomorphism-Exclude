module

public import GITheory.Abelian.Types.SynchronizedSource
public import GITheory.Group.Maps

@[expose] public section

/-!
# Generating synchronized lifts

Take one simultaneous copy of each old generator and one independent
copy of each kernel generator per label. This generates the entire
synchronized group and hence both its copied and its denoted images.
-/

namespace GI.Abelian.Types.Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F G V)

variable [DecidableEq (Index ρ H)] (rows : List (Index ρ H)) (s : List G) (k : List H)

def patchesOf := rows.flatMap fun a => k.map (p.single ρ a)

def generators := s.map (p.together ρ) ++ p.patchesOf ρ rows k

theorem generators_length :
    (p.generators ρ rows s k).length = s.length + rows.length * k.length := by
  simp only [generators,patchesOf,List.length_append,List.length_map,List.length_flatMap,
    List.map_const',List.sum_replicate,smul_eq_mul]

variable [Finite V]

theorem patches_generated (hr : ∀ a, a ∈ rows) (hk : listGroup k = ⊤) :
    listGroup (p.patchesOf ρ rows k) = (p.outer ρ).ker := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro z hz
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hz
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp ha
    exact MonoidHom.mem_ker.mpr rfl
  · intro z hz
    obtain ⟨f,rfl⟩ := (p.separately_range ρ).ge hz
    change f ∈ (listGroup (p.patchesOf ρ rows k)).comap (p.separately ρ)
    have := finite_index ρ H
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro a
    have h : listGroup k ≤ (listGroup (p.patchesOf ρ rows k)).comap (p.single ρ a) := by
      apply (Subgroup.closure_le _).mpr
      intro g hg
      exact Subgroup.subset_closure (List.mem_flatMap.mpr
        ⟨a,hr a,List.mem_map.mpr ⟨g,hg,rfl⟩⟩)
    exact h (hk.ge (Subgroup.mem_top _))

theorem generated (hr : ∀ a, a ∈ rows) (hs : listGroup s = ⊤) (hk : listGroup k = ⊤) :
    listGroup (p.generators ρ rows s k) = ⊤ := by
  rw [generators,listGroup_append,listGroup_map,hs,Subgroup.map_top,
    p.patches_generated ρ rows k hr hk,← top_inf_eq (p.outer ρ).ker]
  apply generated_by_image_kernel _ le_top
  apply le_antisymm (Subgroup.map_mono le_top)
  rintro _ ⟨z,_,rfl⟩
  exact ⟨_,⟨p.lift (p.outer ρ z),rfl⟩,p.right_inv _⟩

end GI.Abelian.Types.Projection
