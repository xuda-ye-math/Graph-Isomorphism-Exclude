module

public import GITheory.LogSquared.Classical.Limited
public import GITheory.LogSquared.Classical.Lines
public import GITheory.LogSquared.Classical.Spanning

@[expose] public section

/-!
# Spanning vectors with distinct projective images

The result specifies actual nonzero representatives, not a decision
procedure for arbitrary subspaces. Starting from the short vector, only
the supplied generators and their inverses enter the search.
-/

namespace GI.LogSquared.Classical.Natural
open GI.FiniteAlgebra Submodule Sift

variable {K G J V : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G] [Group J]
    (Q : ProjectiveRight K J V)

def Listed (x : V) (b : ℕ) (t : List V) : Prop :=
  t.length ≤ b ∧ (∀ y ∈ t, y ≠ 0) ∧ (t.map (fun y => K ∙ y)).Nodup ∧
    Spans K t ∧ ∀ L, L ∈ t.map (fun y => K ∙ y) ↔ ∃ j, Q.subspaces.act (K ∙ x) j = L

theorem line_move (x : V) (j : J) :
    Q.subspaces.act (K ∙ x) j = K ∙ Q.act j x := by
  change (K ∙ x).map (Q.act j).toLinearMap = _
  rw [Submodule.map_span,Set.image_singleton]
  rfl

def readLines (x : V) (r : List J) := r.map (fun j => Q.act j x)

theorem read_map (x : V) (r : List J) :
    (readLines Q x r).map (fun y => K ∙ y) = r.map (Q.subspaces.act (K ∙ x)) := by
  rw [readLines,List.map_map]
  exact congrArg (fun f => r.map f) (funext fun j => (line_move Q x j).symm)

theorem listed_of_reps (π : G →* J) (ρ : G →* (V ≃ₗ[K] V)) (hl : Lifts Q π ρ)
    (hi : GI.Linear.Irreducible ρ) {x : V} (hx : x ≠ 0) {b : ℕ} {r : List J}
    (hr : r.length ≤ b) (hd : (r.map (Q.subspaces.act (K ∙ x))).Nodup)
    (hc : ∀ j, ∃ a ∈ r, Q.subspaces.act (K ∙ x) a = Q.subspaces.act (K ∙ x) j) :
    Listed Q x b (readLines Q x r) := by
  unfold Listed
  rw [read_map]
  refine ⟨by simpa only [readLines,List.length_map] using hr,?_,hd,?_,?_⟩
  · intro y hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact fun he => hx ((Q.act j).injective (he.trans (map_zero _).symm))
  · unfold Spans
    rw [eq_top_iff,← hi.range.orbit_span hx]
    apply Submodule.span_le.mpr
    rintro y ⟨a,rfl⟩
    obtain ⟨g,hg⟩ := a.property
    obtain ⟨j,hj,he⟩ := hc (π g)⁻¹
    rw [hl,hg,line_move] at he
    have hmem : Q.act j x ∈ readLines Q x r := List.mem_map_of_mem hj
    have hle : K ∙ Q.act j x ≤ span K {y | y ∈ readLines Q x r} :=
      Submodule.span_mono (Set.singleton_subset_iff.mpr hmem)
    rw [he] at hle
    exact hle (Submodule.mem_span_singleton_self _)
  intro L
  rw [List.mem_map]
  exact ⟨fun ⟨j,_,hj⟩ => ⟨j,hj⟩,fun ⟨j,hj⟩ => hj ▸ hc j⟩

variable [DecidableEq (Submodule K V)]

def lineReps (x : V) (s : List J) (b : ℕ) := stages Q.subspaces (K ∙ x) s b

theorem listed (π : G →* J) (ρ : G →* (V ≃ₗ[K] V)) (hl : Lifts Q π ρ)
    (hi : GI.Linear.Irreducible ρ) {x : V} (hx : x ≠ 0) {b : ℕ}
    (hc : Covered (Q.subspaces.act (K ∙ x)) b) (s : List J) (hs : listGroup s = ⊤) :
    Listed Q x b (readLines Q x (lineReps Q x s b)) :=
  listed_of_reps Q π ρ hl hi hx (width _ _ hc (stages_nodup _ _ _ _))
    (stages_nodup _ _ _ _) (fun j => bounded_complete _ _ _ hc (by rw [hs]; exact Subgroup.mem_top j))

end GI.LogSquared.Classical.Natural

