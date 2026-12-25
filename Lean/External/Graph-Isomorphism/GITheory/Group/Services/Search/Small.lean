module

public import GITheory.Group.Services.Search.Centralizer

@[expose] public section

/-!
# Bounded enumeration inside a generated subgroup

The right regular action needs no ambient list. If the generated
subgroup has order at most m, m rounds give the entire subgroup and
every intermediate list has length at most m.
-/

namespace GI.Service

variable {G X : Type*} [Group G]

def right (G : Type*) [Group G] : RightAction G G where
  act x g := x * g
  act_one := mul_one
  act_mul x g h := (mul_assoc x g h).symm

variable [DecidableEq G]

def elements (s : List G) (m : ℕ) := Sift.stages (right G) 1 s m

theorem elements_bound [Finite G] (s : List G) (m : ℕ) :
    (elements s m).length ≤ Nat.card (listGroup s) := by
  rw [elements,← Sift.reached_card,← Set.ncard_coe_finset]
  apply le_trans _ (Nat.card_coe_set_eq (listGroup s : Set G)).ge
  apply Set.ncard_mono
  intro g hg
  obtain ⟨r,hr,he⟩ := (Sift.mem_reached _ _ _).mp hg
  change 1 * r = g at he
  rw [one_mul] at he
  exact he ▸ Sift.stages_inside _ _ _ _ _ hr

theorem elements_iff [Finite G] (s : List G) {m : ℕ} (hm : Nat.card (listGroup s) ≤ m)
    (g : G) : g ∈ elements s m ↔ g ∈ listGroup s := by
  refine ⟨Sift.stages_inside _ _ _ _ _,fun hg => ?_⟩
  have hc : (right G).act 1 g ∈ Sift.reached (right G) 1 s m := by
    by_contra hn
    have he := Sift.strict_growth _ _ _ hg m hn
    rw [Sift.reached_card] at he
    exact he.not_ge ((elements_bound s m).trans hm)
  obtain ⟨r,hr,he⟩ := (Sift.mem_reached _ _ _).mp hc
  exact (show r = g from mul_left_cancel he) ▸ hr

namespace Domain

variable (D : Domain G X) [Fintype X] [DecidableEq X]

def order (s : List G) :=
  Sift.order (Sift.tentative D.ρ D.points (Sift.strongList D.ρ D.points s))

omit [DecidableEq G] in
theorem order_eq (s : List G) : D.order s = Nat.card (listGroup s) :=
  (Sift.strongList_correct D.ρ
    (Sift.isBase_of_faithful _ D.faithful _ D.covers (listGroup s))).2.2.order_eq

def unpack (a : Option (List G × G)) (m : ℕ) :=
  match a with
  | none => []
  | some (s,u) => (elements s m).map (· * u)

omit [DecidableEq X] [Fintype X] in
theorem unpack_correct [Finite G] (a : Option (List G × G)) (m : ℕ)
    (C : Subgroup G) (hc : accepts a ⊆ (C : Set G)) (hm : Nat.card C ≤ m) :
    (unpack a m).length ≤ m ∧ ∀ g, g ∈ unpack a m ↔ g ∈ accepts a := by
  match a with
  | none => simp [unpack,accepts]
  | some (s,u) =>
    have hu : u ∈ C := hc (mem_rightSet_self _ _)
    have hs : listGroup s ≤ C := by
      intro x hx
      have h := C.mul_mem (hc ((mul_mem_rightSet _ _ _).mpr hx)) (C.inv_mem hu)
      rwa [mul_inv_cancel_right] at h
    have hb := (Subgroup.card_le_of_le hs).trans hm
    rw [unpack,List.length_map]
    refine ⟨(elements_bound _ _).trans hb,?_⟩
    intro g
    rw [List.mem_map,accepts]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (mul_mem_rightSet _ _ _).mpr ((elements_iff s hb _).mp hz)
    intro h
    exact ⟨_,(elements_iff s hb _).mpr (mem_rightSet.mp h),inv_mul_cancel_right ..⟩

end Domain
end GI.Service
