module

public import GITheory.Bound.Cyclic.Cover
public import GITheory.Group.Services.Search.Piece

@[expose] public section

/-!
# The cyclic kernel visible at a single exponent

Inside J/A^j take the image of A. It is still normal and cyclic.
Its size is at most j, even if the quotient J/A has very large
order. The list of generators is computed directly from cyclic lifts.
-/

namespace GI.Faithful.TopBase

variable {d : ℕ} (J : TopBase d) (j : ℕ)

def visible := J.subgroup.map (J.transition j)

instance normal_visible : (J.visible j).Normal :=
  Subgroup.Normal.map inferInstance _ (J.onto j)

instance cyclic_visible : IsCyclic (J.visible j) :=
  isCyclic_of_surjective _ ((J.transition j).subgroupMap_surjective J.subgroup)

theorem transition_ker : (J.transition j).ker = Powers.group J.subgroup j := by
  ext g
  obtain ⟨y,rfl⟩ := J.cover.project_surjective g
  change y ∈ (J.powerCover j).project.ker ↔ _
  rw [(J.powerCover j).ker_project]
  rfl

theorem killed (g : J.visible j) : g ^ j = 1 := by
  apply Subtype.ext
  rw [Subgroup.coe_pow,Subgroup.coe_one]
  obtain ⟨x,hx,he⟩ := g.property
  rw [← he,← map_pow,← MonoidHom.mem_ker,J.transition_ker]
  exact ⟨x,hx,rfl⟩

theorem visible_order (hj : 0 < j) : Nat.card (J.visible j) ≤ j := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := J.visible j)
  rw [← hg]
  exact orderOf_le_of_pow_eq_one hj (J.killed _ g)

def images := J.cyclicLifts.map ((J.transition j).comp J.cover.project)

theorem images_exact : listGroup (J.images j) = J.visible j := by
  rw [visible,subgroup,← listGroup_map,List.map_map]
  rfl

def localGens := Service.fullList (J.visible j) (J.images j) (J.images_exact j)

theorem localGens_exact : listGroup (J.localGens j) = ⊤ := Service.fullList_eq _ _ _

theorem localGens_length : (J.localGens j).length = J.cyclicLifts.length := by
  simp [localGens,Service.fullList,Service.liftList,images]

variable {J}

theorem mem_visible {x y : J.cover.group}
    (h : (J.powerCover 1).project x = (J.powerCover 1).project y) :
    (J.powerCover j).project x * ((J.powerCover j).project y)⁻¹ ∈ J.visible j := by
  have ha := ((J.powerCover 1).project_eq_iff x y).mp h
  change J.cover.project (x * y⁻¹) ∈ Powers.group J.subgroup 1 at ha
  rw [Powers.one] at ha
  refine ⟨_,ha,?_⟩
  change (J.transition j) (J.cover.project _) = (J.transition j) (J.cover.project x) *
    ((J.transition j) (J.cover.project y))⁻¹
  rw [map_mul,map_inv,map_mul,map_inv]

end GI.Faithful.TopBase
