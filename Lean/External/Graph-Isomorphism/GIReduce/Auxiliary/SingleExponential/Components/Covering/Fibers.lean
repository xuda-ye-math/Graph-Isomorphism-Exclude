module

public import GITheory.Auxiliary.SingleExponential.Components.Covering.Crossing
public import GIReduce.Position.Batches.Transversal

@[expose] public section

/-!
# Subsets indexed by right cosets

The subset belonging to a coset consists of the images of the base
point by its representatives. Equal subsets are allowed. Each subset
is a translate of the orbit of the base point under the subgroup.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Covering

open GI.Position.Batches

variable {G X Y : Type*} [Group G] (ρ : RightAction G X) (z : X) (J : Subgroup G)

abbrev atCoset (g : G) := (cosets J).act (QuotientGroup.mk 1) g

theorem reaches_coset (i : G ⧸ J) : ∃ g, atCoset J g = i := by
  refine ⟨i.out⁻¹,?_⟩
  rw [atCoset,cosets_apply,inv_inv,QuotientGroup.out_eq']

theorem move_index (g h : G) : (cosets J).act (atCoset J g) h = atCoset J (g*h) :=
  ((cosets J).act_mul _ _ _).symm

theorem transitive (i j : G ⧸ J) : ∃ g, (cosets J).act i g = j := by
  obtain ⟨g,rfl⟩ := reaches_coset J i
  obtain ⟨h,rfl⟩ := reaches_coset J j
  exact ⟨g⁻¹*h,by rw [move_index,mul_inv_cancel_left]⟩

def fiber (i : G ⧸ J) : Set X :=
  {x | ∃ g, atCoset J g = i ∧ ρ.act z g = x}

theorem inhabited (i : G ⧸ J) : (fiber ρ z J i).Nonempty := by
  obtain ⟨g,rfl⟩ := reaches_coset J i
  exact ⟨_,g,rfl,rfl⟩

theorem covers (ht : ∀ x, ∃ g, ρ.act z g = x) (x : X) : ∃ i, x ∈ fiber ρ z J i := by
  obtain ⟨g,rfl⟩ := ht x
  exact ⟨_,g,rfl,rfl⟩

theorem move {i : G ⧸ J} {x : X} (h : x ∈ fiber ρ z J i) (g : G) :
    ρ.act x g ∈ fiber ρ z J ((cosets J).act i g) := by
  obtain ⟨k,rfl,rfl⟩ := h
  exact ⟨k*g,(move_index J k g).symm,ρ.act_mul _ _ _⟩

theorem equivariant (i : G ⧸ J) (x : X) (g : G) :
    ρ.act x g ∈ fiber ρ z J ((cosets J).act i g) ↔ x ∈ fiber ρ z J i := by
  refine ⟨fun h => ?_,fun h => move ρ z J h g⟩
  simpa only [RightAction.act_inv] using move ρ z J h g⁻¹

theorem local_transitive {i : G ⧸ J} {x y : X}
    (hx : x ∈ fiber ρ z J i) (hy : y ∈ fiber ρ z J i) :
    ∃ g ∈ (cosets J).stabilizer i, ρ.act x g = y := by
  obtain ⟨g,rfl,rfl⟩ := hx
  obtain ⟨h,e,rfl⟩ := hy
  refine ⟨g⁻¹*h,?_,by rw [← ρ.act_mul,mul_inv_cancel_left]⟩
  rw [RightAction.mem_stabilizer,move_index,mul_inv_cancel_left,e]

def orbit : Set X := {x | ∃ g ∈ J, ρ.act z g = x}

theorem orbit_size : (orbit ρ z J).ncard = (ρ.stabilizer z).relIndex J := by
  let := MulAction.compHom X (ρ.toPerm.comp J.subtype)
  have he : (ρ.stabilizer z).subgroupOf J = MulAction.stabilizer J z := by
    ext g
    exact ρ.act_eq_iff z z g.val
  have ho : orbit ρ z J = MulAction.orbit J z := by
    ext x
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨(⟨g,hg⟩ : J)⁻¹,ρ.inv_toPerm_apply g z⟩
    · rintro ⟨g,rfl⟩
      exact ⟨g.val⁻¹,J.inv_mem g.property,rfl⟩
  rw [Subgroup.relIndex,he,MulAction.index_stabilizer,ho]

theorem translate (g : G) :
    fiber ρ z J (atCoset J g) = ρ.actEquiv g '' orbit ρ z J := by
  ext x
  constructor
  · rintro ⟨k,e,rfl⟩
    refine ⟨_,⟨k*g⁻¹,(cosets_iff J k g).mp e,rfl⟩,?_⟩
    rw [ρ.act_mul]
    exact ρ.inv_act _ _
  · rintro ⟨_,⟨k,hk,rfl⟩,rfl⟩
    exact ⟨k*g,(cosets_iff J _ _).mpr (by rwa [mul_inv_cancel_right]),ρ.act_mul _ _ _⟩

theorem fiber_size (i : G ⧸ J) : (fiber ρ z J i).ncard = (ρ.stabilizer z).relIndex J := by
  obtain ⟨g,rfl⟩ := reaches_coset J i
  rw [translate,Set.ncard_image_of_injective _ (ρ.actEquiv g).injective,orbit_size]

end GI.Auxiliary.SingleExponential.Components.Covering
