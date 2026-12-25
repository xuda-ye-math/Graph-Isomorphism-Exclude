module

public import GIReduce.Abelian.Preliminary.Request

@[expose] public section

/-!
# Constructing the normalized request by a single top projection

The simultaneous subgroup maps onto the full top at both entry points.
The second coset therefore supplies the successful top coset directly.
Only its projected generators and representative need to be lifted on
the first side. The old second subgroup is reused without modification.
-/

namespace GI.Abelian.Preliminary.Request

open GI.Faithful

variable {H G Q I : Type*} [Group H] [Group G] [Group Q]
  {K : I → Type*} [∀ i, Group (K i)] (r : Request H)
  (θ : H →* Q) (L : Lifts θ r.left)

def anchor := L.pick (θ r.second.rep)

def rebase : Request H where
  first := (r.second.generators.map θ).map L.pick ++ L.kernel
  second := ⟨r.second.generators,r.second.rep * (r.anchor θ L)⁻¹⟩

theorem rebase_size :
    (r.rebase θ L).first.length = r.second.generators.length + L.kernel.length ∧
    (r.rebase θ L).second.generators.length = r.second.generators.length := by
  simp [rebase]

variable (q : H →* G) (π : G →* Q) (hθ : θ = π.comp q) (hfull : r.left.map θ = ⊤)

include hfull in
theorem rebase_left :
    (r.rebase θ L).left = restrictTop θ r.left (r.right.map θ) := by
  have hk : listGroup (r.second.generators.map θ) ≤ r.left.map θ := hfull.symm ▸ le_top
  exact (L.generated _ hk).trans (by rw [listGroup_map]; rfl)

include hθ in
theorem restrict_image (A : Subgroup H) (P : Subgroup Q) :
    (restrictTop θ A P).map q = restrictTop π (A.map q) P := by
  subst θ
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,ha.1,rfl⟩,ha.2⟩
  rintro ⟨⟨a,ha,rfl⟩,hp⟩
  exact ⟨a,⟨ha,hp⟩,rfl⟩

include hθ hfull

theorem rebase_images :
    (r.rebase θ L).left.map q = restrictTop π (r.left.map q) (r.right.map θ) ∧
    (r.rebase θ L).right.map q = restrictTop π (r.right.map q) (r.right.map θ) := by
  constructor
  · rw [r.rebase_left θ L hfull,restrict_image θ q π hθ]
  change r.right.map q = _
  refine (inf_eq_left.mpr ?_).symm
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨a,ha,by rw [hθ]; rfl⟩

theorem normalized_top :
    Normalization π (r.left.map q) (r.right.map q) (q r.second.rep)
      (q (r.anchor θ L)) (q r.second.rep) (r.right.map θ) := by
  have ht : θ r.second.rep ∈ r.left.map θ := hfull.symm ▸ Subgroup.mem_top _
  have he : π (q (r.anchor θ L)) = π (q r.second.rep) := by
    have h := L.maps _ ht
    change θ (r.anchor θ L) = _ at h
    exact (DFunLike.congr_fun hθ _).symm.trans (h.trans (DFunLike.congr_fun hθ _))
  refine ⟨⟨_,L.inside _ ht,rfl⟩,mem_rightSet_self _ _,he,?_⟩
  rw [topTarget,project_coset,Subgroup.map_map,Subgroup.map_map,← hθ,hfull,he]
  exact (Set.univ_inter _).symm

theorem rebase_direct (e : π.ker ≃* (∀ i, K i)) (ha : Covers π e (r.left.map q))
    (hb : Independent π e (r.right.map q)) : (r.rebase θ L).Normalized q π e := by
  obtain ⟨h₁,h₂⟩ := r.rebase_images θ L q π hθ hfull
  rw [Normalized,h₁,h₂]
  change Direct _ _ _ _ (q (r.second.rep * (r.anchor θ L)⁻¹))
  rw [map_mul,map_inv]
  exact (r.normalized_top θ L q π hθ hfull).direct ha hb

theorem rebase_target :
    (fun x => x * q (r.anchor θ L)) '' (r.rebase θ L).target q = r.target q := by
  obtain ⟨h₁,h₂⟩ := r.rebase_images θ L q π hθ hfull
  rw [target_eq,target_eq,h₁,h₂,show (r.rebase θ L).second.rep =
    r.second.rep * (r.anchor θ L)⁻¹ from rfl,map_mul,map_inv]
  exact (r.normalized_top θ L q π hθ hfull).restore

end GI.Abelian.Preliminary.Request
