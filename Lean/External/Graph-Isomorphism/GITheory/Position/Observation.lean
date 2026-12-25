module

public import GITheory.Position.Detection

@[expose] public section

/-!
# Stabilizer actions in an ambient group

An observation is defined on a subgroup, as for the action of a setwise
stabilizer on its children. Both endpoints of a composition step are
intersected with this subgroup before taking images.
-/

namespace GI.Position

universe u v
variable {S : Type u} [Group S]

structure Observation (S : Type u) [Group S] where
  C : Subgroup S
  Q : Type v
  group : Group Q
  finite : Finite Q
  act : C →* Q

attribute [instance] Observation.group Observation.finite

namespace Observation

variable (O : Observation S)

def image (K : Subgroup S) : Subgroup O.Q := (K.subgroupOf O.C).map O.act

noncomputable def size (K : Subgroup S) := Nat.card (O.image K)

def silent : Subgroup S := O.act.ker.map O.C.subtype

theorem silent_le : O.silent ≤ O.C := Subgroup.map_subtype_le _

theorem mem_silent {x : S} (h : x ∈ O.C) : x ∈ O.silent ↔ O.act ⟨x,h⟩ = 1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact MonoidHom.mem_ker.mp hy
  · intro he
    exact ⟨⟨x,h⟩, MonoidHom.mem_ker.mpr he, rfl⟩

theorem image_mono {A B : Subgroup S} (h : A ≤ B) : O.image A ≤ O.image B :=
  Subgroup.map_mono (Subgroup.comap_mono h)

theorem size_mono {A B : Subgroup S} (h : A ≤ B) : O.size A ≤ O.size B :=
  Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective (O.image_mono h))

theorem size_pos (K : Subgroup S) : 0 < O.size K := Nat.card_pos

def restrict (B : Subgroup S) : (O.C.subgroupOf B) →* O.Q :=
  O.act.comp ((B.subtype.comp (O.C.subgroupOf B).subtype).codRestrict O.C fun x => x.property)

theorem restrict_range (B : Subgroup S) : (O.restrict B).range = O.image B := by
  apply Subgroup.ext
  intro z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x.val.val,x.property⟩, x.val.property,rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨⟨x.val,hx⟩,x.property⟩,rfl⟩

theorem restrict_map {B : Subgroup S} (K : Subgroup B) :
    (K.subgroupOf (O.C.subgroupOf B)).map (O.restrict B) = O.image (K.map B.subtype) := by
  apply Subgroup.ext
  intro z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x.val.val,x.property⟩, ⟨x.val,hx,rfl⟩, rfl⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨⟨y,hx⟩, hy,rfl⟩

variable {B : Subgroup S} {T : Type*} [Group T] {p : B →* T}

def reads (L : Lift p) : Prop :=
  L.J.map B.subtype ≤ O.C ∧ ¬ L.J.map B.subtype ≤ O.silent

theorem restriction (L : Lift p) (h : O.reads L) :
    ∃ hc : L.J ≤ O.C.subgroupOf B, ∃ x, O.restrict B (Subgroup.inclusion hc x) ≠ 1 := by
  have hc : L.J ≤ O.C.subgroupOf B := fun x hx => h.1 ⟨x,hx,rfl⟩
  refine ⟨hc, ?_⟩
  by_contra! he
  apply h.2
  rintro _ ⟨x,hx,rfl⟩
  exact (O.mem_silent (hc hx)).mpr (he ⟨x,hx⟩)

theorem read_size [Finite S] [IsSimpleGroup T] [Group.IsPerfect T]
    (L : Lift p) (h : O.reads L) :
    O.size (p.ker.map B.subtype) * Nat.card T = O.size B := by
  obtain ⟨hc, ha⟩ := O.restriction L h
  have he := L.local_order hc (O.restrict B) ha
  rw [O.restrict_map, O.restrict_range] at he
  exact he

end Observation
end GI.Position
