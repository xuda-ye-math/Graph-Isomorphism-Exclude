module

public import GITheory.LogSquared.Models.Named
public import GITheory.LogSquared.Models.Identify

@[expose] public section

/-!
# Recovering a central epimorphism and its fibers from the checked readout
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

variable {G : Type} [Group G] [DecidableEq T] [DecidableEq (Central G)]
    {u : List T} {v : List (Central G)} {R : List (T × Central G)}

def project (R : List (T × Central G)) (g : G) : T :=
  back R (QuotientGroup.mk' _ g)

def fiber (R : List (T × Central G)) (w : List G) (t : T) : List G :=
  w.filter fun g => decide (project R g = t)

def lift (R : List (T × Central G)) (w : List G) (t : T) : G :=
  (fiber R w t).headD 1

theorem project_spec (hu : ∀ x, x ∈ u) (hv : ∀ y, y ∈ v)
    (hr : identify u v = some R) :
    ∃ p : G →* T, project R = ⇑p ∧ Function.Surjective p ∧ p.ker = Subgroup.center G := by
  obtain ⟨e,_,he⟩ := identify_sound hu hv hr
  let q := QuotientGroup.mk' (Subgroup.center G)
  refine ⟨e.symm.toMonoidHom.comp q, ?_, e.symm.surjective.comp
    (QuotientGroup.mk'_surjective _), ?_⟩
  · funext g
    rw [project,he]
    rfl
  · ext g
    change e.symm (q g) = 1 ↔ _
    rw [← map_one e.symm, e.symm.injective.eq_iff]
    exact QuotientGroup.eq_one_iff g

theorem mem_fiber {w : List G} (hw : ∀ g, g ∈ w) (g : G) (t : T) :
    g ∈ fiber R w t ↔ project R g = t := by
  simp only [fiber,List.mem_filter,hw,true_and,decide_eq_true_eq]

theorem project_lift (hu : ∀ x, x ∈ u) (hv : ∀ y, y ∈ v)
    (hr : identify u v = some R) {w : List G} (hw : ∀ g, g ∈ w) (t : T) :
    project R (lift R w t) = t := by
  obtain ⟨p,he,hp,_⟩ := project_spec hu hv hr
  obtain ⟨g,hg⟩ := hp t
  have h : g ∈ fiber R w t := (mem_fiber hw g t).mpr (he.symm ▸ hg)
  apply (mem_fiber hw _ _).mp
  unfold lift
  cases ht : fiber R w t with
  | nil => simp [ht] at h
  | cons x xs => simp

end GI.LogSquared.Models

