module

public import GITheory.Group.Simple.Alternating.Stabilizer

@[expose] public section

/-!
# Canonical alternating support by two majority tests

A pair passes if more than half the letters complete it to a three-cycle
in the subgroup. A letter is inactive if more than three quarters of all
letters form passing pairs with it. Two passing pairs with a common first
letter give a three-cycle by cancelling a common anchor. Applying this
twice shows that every inactive triple is in the subgroup.
-/

namespace GI.Simple.Support

open Equiv

variable {X : Type*} [Fintype X] [DecidableEq X] (U : Subgroup (alternatingGroup X))

def triple (x y z : X) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ swap x y * swap x z ∈ U.map (alternatingGroup X).subtype

theorem rotate {x y z : X} (h : triple U x y z) : triple U y z x := by
  obtain ⟨hxy,hxz,hyz,hm⟩ := h
  refine ⟨hyz,hxy.symm,hxz.symm,?_⟩
  rw [← swap_mul_swap_mul_swap hxz.symm hyz.symm,swap_comm y x,swap_comm z x,
    mul_assoc _ (swap x y),swap_mul_self,mul_one]
  exact hm

theorem cancel {x y z a : X} (hyz : y ≠ z) (h : triple U x y a) (k : triple U x z a) :
    triple U x y z := by
  refine ⟨h.1,k.1,hyz,?_⟩
  have hm := (U.map (alternatingGroup X).subtype).mul_mem h.2.2.2
    ((U.map (alternatingGroup X).subtype).inv_mem k.2.2.2)
  rwa [mul_inv_rev,swap_inv,swap_inv,mul_assoc,← mul_assoc (swap x a),swap_mul_self,one_mul] at hm

variable [DecidablePred (· ∈ U)]

instance tripleDecidable (x y z : X) : Decidable (triple U x y z) :=
  if h : x ≠ y ∧ x ≠ z ∧ y ≠ z then
    let g : alternatingGroup X :=
      ⟨_,(Perm.isThreeCycle_swap_mul_swap_same h.1 h.2.1 h.2.2).mem_alternatingGroup⟩
    decidable_of_iff (g ∈ U) (by
      rw [← Subgroup.mem_map_iff_mem (alternatingGroup X).subtype_injective]
      exact ⟨fun he => ⟨h.1,h.2.1,h.2.2,he⟩,fun he => he.2.2.2⟩)
  else isFalse fun he => h ⟨he.1,he.2.1,he.2.2.1⟩

def anchors (x y : X) : Finset X := Finset.univ.filter (triple U x y)

def paired (x y : X) : Prop := Fintype.card X < 2 * (anchors U x y).card

instance pairDecidable (x y : X) : Decidable (paired U x y) :=
  inferInstanceAs (Decidable (Fintype.card X < 2 * (anchors U x y).card))

def partners (x : X) : Finset X := Finset.univ.filter (fun a => paired U a x)

def active : Finset X :=
  Finset.univ.filter fun x => 4 * (partners U x).card ≤ 3 * Fintype.card X

theorem mem_anchors (x y z : X) : z ∈ anchors U x y ↔ triple U x y z := by simp [anchors]

theorem mem_partners (a x : X) : a ∈ partners U x ↔ paired U a x := by simp [partners]

theorem inactive (x : X) : x ∉ active U ↔ 3 * Fintype.card X < 4 * (partners U x).card := by
  simp [active]

theorem triangle {x y z : X} (hyz : y ≠ z) (hy : paired U x y) (hz : paired U x z) :
    triple U x y z := by
  have hi := Finset.card_union_add_card_inter (anchors U x y) (anchors U x z)
  have hle := Finset.card_le_univ (anchors U x y ∪ anchors U x z)
  unfold paired at hy hz
  obtain ⟨a,ha⟩ := Finset.card_pos.mp
    (show 0 < (anchors U x y ∩ anchors U x z).card by omega)
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp ha
  exact cancel U hyz ((mem_anchors U _ _ _).mp h₁) ((mem_anchors U _ _ _).mp h₂)

theorem pair {x y : X} (hx : x ∉ active U) (hy : y ∉ active U) (hne : x ≠ y) :
    paired U x y := by
  have hl : partners U x ∩ partners U y ⊆ anchors U x y := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp ha
    exact (mem_anchors U _ _ _).mpr (rotate U (triangle U hne
      ((mem_partners U _ _).mp h₁) ((mem_partners U _ _).mp h₂)))
  have h := Finset.card_le_card hl
  have hi := Finset.card_union_add_card_inter (partners U x) (partners U y)
  have hle := Finset.card_le_univ (partners U x ∪ partners U y)
  rw [inactive] at hx hy
  unfold paired
  omega

theorem triple_inactive {x y z : X} (hx : x ∉ active U) (hy : y ∉ active U)
    (hz : z ∉ active U) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    triple U x y z :=
  triangle U hyz (pair U hx hy hxy) (pair U hx hz hxz)

end GI.Simple.Support
