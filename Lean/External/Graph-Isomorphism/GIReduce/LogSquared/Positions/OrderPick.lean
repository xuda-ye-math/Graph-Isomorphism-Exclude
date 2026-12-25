module

public import GIReduce.LogSquared.Positions.OrderWalk

@[expose] public section

/-! # Choose a canonical transporter of one point, with a subgroup element for each missing image -/

noncomputable section
set_option autoImplicit false
namespace GI.Service.Domain.Ordered

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] (D : Domain G X)
variable (s : List G)

def anchor (x y : X) := (hit D s x 1 y).getD 1

theorem anchor_mem (x y : X) : anchor D s x y ∈ listGroup s := by
  unfold anchor
  cases e : hit D s x 1 y with
  | none => exact (listGroup s).one_mem
  | some g => simpa [mem_rightSet] using (hit_spec D s e).1

theorem anchor_image (x : X) {g : G} (hg : g ∈ listGroup s) :
    D.ρ.act x (anchor D s x (D.ρ.act x g)) = D.ρ.act x g := by
  have h := (hit_iff D s x 1 (D.ρ.act x g)).mpr ⟨g,by simpa [mem_rightSet],rfl⟩
  obtain ⟨w,e⟩ := Option.isSome_iff_exists.mp h
  rw [anchor,e,Option.getD_some]
  exact (hit_spec D s e).2

def pick (x y : X) := least D (D.pointwise [x] s) (anchor D s x y)

theorem pick_spec (x y : X) :
    pick D s x y ∈ listGroup s ∧ D.ρ.act x (pick D s x y) = D.ρ.act x (anchor D s x y) := by
  have h : pick D s x y * (anchor D s x y)⁻¹ ∈ listGroup (D.pointwise [x] s) :=
    mem_rightSet.mp (least_mem D _ _)
  obtain ⟨hm,hx⟩ := (D.pointwise_iff _ _ _).mp h
  have e := hx x (List.mem_singleton_self x)
  rw [D.ρ.act_mul,← D.ρ.act_eq_iff] at e
  exact ⟨by simpa using (listGroup s).mul_mem hm (anchor_mem D s x y),e.symm⟩

theorem anchor_eq {t : List G} (he : listGroup s = listGroup t) (x y : X) :
    D.ρ.act x (anchor D s x y) = D.ρ.act x (anchor D t x y) := by
  have b : (hit D s x 1 y).isSome = (hit D t x 1 y).isSome := by
    apply Bool.eq_iff_iff.mpr
    rw [hit_iff,hit_iff,he]
  unfold anchor
  cases a : hit D s x 1 y <;> cases c : hit D t x 1 y <;> simp [a,c] at b ⊢
  exact (hit_spec D s a).2.trans (hit_spec D t c).2.symm

theorem pick_eq {t : List G} (he : listGroup s = listGroup t) (x y : X) :
    pick D s x y = pick D t x y := by
  apply least_eq
  apply (rightSet_eq_iff _ _ _ _).mpr
  constructor
  · ext g
    rw [D.pointwise_iff,D.pointwise_iff,he]
  rw [mem_rightSet,D.pointwise_iff]
  refine ⟨(listGroup s).mul_mem (he.symm ▸ anchor_mem D t x y)
    ((listGroup s).inv_mem (anchor_mem D s x y)),?_⟩
  intro z hz
  rw [List.mem_singleton.mp hz,D.ρ.act_mul,← D.ρ.act_eq_iff]
  exact anchor_eq D s he x y

end GI.Service.Domain.Ordered
end
