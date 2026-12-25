module

public import GIReduce.Abelian.Preliminary.Pairs
public import GIReduce.Bound.Intersection.Numbered

@[expose] public section

/-!
# Restoring the two supplied chart cosets

The denoted intersection may be supplied by any lifted coset on the
chart with the correct image. Pull this answer inside the simultaneous
source by the paired algorithm, then project to the original chart.
This preserves the first side even if it omits invisible lifts.
-/

namespace GI.Abelian.Preliminary

open GI.FiniteAlgebra.Transport GI.Service

variable {D U G P X Y : Type*} [Group D] [Group U] [Group G] [Group P]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  (f : D →* U) (φ : U →* P) (s : List D) (r : List U)
  (L : Domain D X) (R : Domain φ.range Y)

def chartAnswer (t : Option (GeneratorCoset φ.range)) : Option (GeneratorCoset P) :=
  (t.map (pullCoset (φ.rangeRestrict.comp f) s (r.map φ.rangeRestrict) L R)).map
    (GeneratorCoset.project (φ.comp f))

theorem chart_length (t : Option (GeneratorCoset φ.range)) (n : ℕ)
    (ht : ∀ b, t = some b → b.generators.length ≤ n)
    (u : GeneratorCoset P) (hu : chartAnswer f φ s r L R t = some u) :
    u.generators.length ≤ n + (s.length + r.length + (Fintype.card Y + Fintype.card X) *
      (Fintype.card X + Fintype.card Y)) := by
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hu
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hv
  rw [GeneratorCoset.project,List.length_map]
  refine (pull_length _ _ _ L R b).trans ?_
  rw [List.length_map]
  exact Nat.add_le_add_right (ht b hb) _

variable (q : U →* G) (hφ : φ.ker ≤ q.ker) (hs : listGroup s = ⊤) (hr : listGroup r = q.ker)

include hs hr

theorem chart_exact (S : Set G) (t : Option (GeneratorCoset φ.range))
    (ht : chartDenote q φ hφ '' answers t = (↑(q.comp f).range : Set G) ∩ S) :
    answers (chartAnswer f φ s r L R t) =
      (↑(φ.comp f).range : Set P) ∩ φ '' (q ⁻¹' S) := by
  have hden : listGroup (r.map φ.rangeRestrict) = (chartDenote q φ hφ).ker := by
    rw [listGroup_map,hr,chartDenote_ker]
  have hsub : chartDenote q φ hφ '' answers t ⊆
      ((chartDenote q φ hφ).comp (φ.rangeRestrict.comp f)).range := by
    rw [ht,chartDenote_comp]
    exact Set.inter_subset_left
  have hp := pull_answer (φ.rangeRestrict.comp f) s _ L R _ hs hden t hsub
  rw [chartDenote_comp,ht] at hp
  refine (GI.Faithful.projected_solutions _ _).trans ?_
  exact (congrArg (fun S => (φ.comp f) '' S) hp).trans (chart_intersection f q φ hφ S)

theorem chart_cosets (B : Subgroup G) (z : G) (u v : GeneratorCoset P)
    (hu : u.solutions = (↑(φ.comp f).range : Set P))
    (hv : v.solutions = φ '' (q ⁻¹' RightSet B z))
    (t : Option (GeneratorCoset φ.range))
    (ht : chartDenote q φ hφ '' answers t = (↑(q.comp f).range : Set G) ∩ RightSet B z) :
    answers (chartAnswer f φ s r L R t) = u.solutions ∩ v.solutions := by
  rw [hu,hv]
  exact chart_exact f φ s r L R q hφ hs hr _ t ht

def chartDomain {m : ℕ} (H : Subgroup (Equiv.Perm (Fin m))) : Domain H (Fin m) where
  ρ := RightAction.ofPerm H.subtype
  faithful := by rw [RightAction.toPerm_ofPerm]; exact H.subtype_injective
  points := List.finRange m
  covers := List.mem_finRange
  nodup := List.nodup_finRange m

end GI.Abelian.Preliminary
