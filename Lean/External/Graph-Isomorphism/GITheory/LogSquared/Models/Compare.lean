module

public import GITheory.LogSquared.Models.Fibers

@[expose] public section

/-!
# Comparing a simple group with the central quotient of a listed cover
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

variable {G : Type} [Group G] [DecidableEq T] [DecidableEq (Central G)]
    {u : List T} {w : List G} {R : List (T × Central G)}

def centralList (w : List G) : List (Central G) :=
  (w.map (QuotientGroup.mk' (Subgroup.center G))).dedup

def compareCover (u : List T) (w : List G) :=
  identify u (centralList w)

theorem central_all (hw : ∀ g, g ∈ w) (x : Central G) : x ∈ centralList w := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) x
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨g,hw g,rfl⟩)

theorem central_length [Finite G] (hw : ∀ g, g ∈ w) :
    (centralList w).length = Nat.card (Central G) := by
  let _ := Fintype.ofFinite (Central G)
  have he : (centralList w).toFinset = Finset.univ :=
    Finset.ext fun x => by simp [central_all hw x]
  have hn : (centralList w).Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup hn, he, Finset.card_univ, Nat.card_eq_fintype_card]

theorem compare_sound (hu : ∀ x, x ∈ u) (hw : ∀ g, g ∈ w) (hr : compareCover u w = some R) :
    ∃ p : G →* T, project R = ⇑p ∧ Function.Surjective p ∧ p.ker = Subgroup.center G ∧
      (∀ t, p (lift R w t) = t) ∧ (∀ t g, g ∈ fiber R w t ↔ p g = t) := by
  obtain ⟨p,he,hp,hk⟩ := project_spec hu (central_all hw) hr
  refine ⟨p,he,hp,hk,?_,?_⟩
  · intro t
    exact (congrFun he _).symm.trans (project_lift hu (central_all hw) hr hw t)
  · intro t g
    rw [mem_fiber hw,he]

theorem compare_complete [Finite G] (h : Complete u) (hw : ∀ g, g ∈ w)
    (e : Central G ≃* T) : ∃ R, compareCover u w = some R := by
  cases he : compareCover u w with
  | some R => exact ⟨R,rfl⟩
  | none => exact ((h _ _ (central_all hw) (central_length hw)).mp he).false e.symm |>.elim

end GI.LogSquared.Models

