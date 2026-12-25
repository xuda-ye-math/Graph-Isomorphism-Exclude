module

public import GITheory.LogSquared.Classical.CentralWords
public import Mathlib.GroupTheory.IsPerfect

@[expose] public section

/-!
# Recovering all lifted values by one finite orbit search

The right action sees only the source coordinate. The second coordinate
records the matrix product in the same order as the word. No equality
test or enumeration in the matrix group is needed by this search.
-/

namespace GI.LogSquared.Classical.Words
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]

def firstAction : RightAction (G × H) G where
  act g a := g*a.1
  act_one g := mul_one g
  act_mul g a b := (mul_assoc g a.1 b.1).symm

def Correct (r : G → H) (ρ : G →* H) : Prop :=
  ∀ x y, ⁅r x,r y⁆ = ρ ⁅x,y⁆

variable {r : G → H} {ρ : G →* H} {s : List G}

theorem generated (hc : Correct r ρ) :
    listGroup (seeds r s) ≤ ((MonoidHom.id G).prod ρ).range := by
  rw [listGroup,Subgroup.closure_le]
  intro z hz
  obtain ⟨x,_,y,_,rfl⟩ := seed_mem.mp hz
  exact ⟨⁅x,y⁆,Prod.ext rfl (hc x y).symm⟩

theorem full [h : Group.IsPerfect G] (hc : Correct r ρ) (hs : ∀ g, g ∈ s) (g : G) :
    (g,ρ g) ∈ listGroup (seeds r s) := by
  have he : (⊤ : Subgroup G) ≤
      (listGroup (seeds r s)).comap ((MonoidHom.id G).prod ρ) := by
    rw [← h.commutator_eq_top,commutator_eq_closure,Subgroup.closure_le]
    intro z hz
    obtain ⟨x,y,rfl⟩ := mem_commutatorSet_iff.mp hz
    exact Subgroup.subset_closure
      (seed_mem.mpr ⟨x,hs x,y,hs y,Prod.ext rfl (hc x y)⟩)
  exact he (Subgroup.mem_top g)

variable [Fintype G] [DecidableEq G]

def values (r : G → H) (s : List G) : List (G × H) :=
  Sift.orbitReps firstAction 1 (seeds r s)

theorem values_nodup (r : G → H) (s : List G) : ((values r s).map Prod.fst).Nodup := by
  simpa only [values,Sift.orbitReps,firstAction,one_mul] using
    Sift.stages_nodup firstAction 1 (seeds r s) (Fintype.card G)

theorem values_length (r : G → H) (s : List G) : (values r s).length ≤ Fintype.card G :=
  Sift.orbitReps_length _ _ _

theorem lookup [Group.IsPerfect G] (hc : Correct r ρ) (hs : ∀ g, g ∈ s) (g : G) (b : H) :
    (g,b) ∈ values r s ↔ b = ρ g := by
  constructor
  · intro h
    obtain ⟨z,e⟩ := generated hc (Sift.orbitReps_inside firstAction 1 (seeds r s) _ h)
    have he : (z,ρ z) = (g,b) := e
    cases he
    rfl
  rintro rfl
  obtain ⟨z,hz,he⟩ := Sift.orbitReps_complete firstAction 1 (seeds r s) (full hc hs g)
  obtain ⟨x,rfl⟩ := generated hc (Sift.orbitReps_inside firstAction 1 (seeds r s) _ hz)
  have hx : x = g := mul_left_cancel (a := (1 : G)) he
  subst x
  exact hz

end GI.LogSquared.Classical.Words
