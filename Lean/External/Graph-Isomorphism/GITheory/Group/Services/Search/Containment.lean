module

public import GITheory.Group.Services.Search.Piece

@[expose] public section

/-!
# Testing containment and computing point stabilizers in a subgroup
-/

namespace GI.Service.Domain

open Subgroup

variable {G X : Type*} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s t : List G)

def outside := s.find? fun g => !(D.member t g)

theorem outside_none (h : D.outside s t = none) : listGroup s ≤ listGroup t := by
  apply (closure_le _).mpr
  intro x hx
  have he := List.find?_eq_none.mp h x hx
  simpa [D.member_iff] using he

theorem outside_some {g : G} (h : D.outside s t = some g) :
    g ∈ listGroup s ∧ g ∉ listGroup t := by
  refine ⟨subset_closure (List.mem_of_find?_eq_some h),?_⟩
  have he := List.find?_some h
  rw [← D.member_iff]
  simpa using he

def stab (x : X) : List (D.ρ.stabilizer x) :=
  liftList _ (D.fix x s) ((D.fix_eq x s).le.trans inf_le_right)

theorem stab_eq (x : X) : listGroup (D.stab s x) = (listGroup s).subgroupOf (D.ρ.stabilizer x) := by
  rw [stab,liftList_eq,D.fix_eq]
  ext g
  rw [mem_subgroupOf,mem_inf,mem_subgroupOf,and_iff_left g.property]

theorem stab_length (x : X) : (D.stab s x).length ≤ (Fintype.card X)^2 := by
  rw [stab,liftList_length]
  exact D.reduce_bound _

def certified (l : List G) (h : ∃ N : Subgroup G, ∃ _ : N.Normal, listGroup l = N ∧
    MinimalNormal N) : Piece G (Fintype.card X) := by
  have : (listGroup l).Normal := by
    obtain ⟨N,hN,he,_⟩ := h
    exact he.symm ▸ hN
  exact D.minimal l rfl (by obtain ⟨N,hN,he,hn⟩ := h; subst N; exact hn)

end GI.Service.Domain
