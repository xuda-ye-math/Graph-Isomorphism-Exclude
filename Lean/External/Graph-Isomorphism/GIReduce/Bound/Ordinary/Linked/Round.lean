module

public import GIReduce.Bound.Ordinary.Linked.Marked

@[expose] public section

/-!
# The numbered problem for a rooted round

Only the target is shifted by the current representative. The
subgroup, top and incidence matrix remain on the source side.
-/

namespace GI.Faithful.Linked.Input

variable {G Q : Type} [Group G] [Group Q] {d m s k n l : ℕ} (t : Input d m s k n G Q)
    (A : Parts t.S.rows (Fin l)) (i : Fin k) (u : ℕ) (b : Fin n → Bool)
    (z : GeneratorCoset (t.S.isotropy i)) (hp : GammaHat d t.S.points.toPerm.range)

def stageProblem : Input d m (s+n) l n (t.groupAt i z) (t.tagsAt i z) where
  system := A.stage t.S i u (t.groupAt i z)
  source := t.source
  target x := b (t.S.points.act x z.rep.val)
  cover := t.cover.comp (t.S.inclusion i (t.groupAt i z))
  faithful := t.faithful.comp ((t.S.isotropy i).subtype_injective.comp
    (t.groupAt i z).subtype_injective)
  generators := t.current i z
  generated := t.current_eq i z
  numbered := t.markedNumber i z hp
  onto := (t.S.tags i (t.groupAt i z)).rangeRestrict_surjective
  incidence p x := (List.finRange k).any fun j =>
    decide (j ∈ A.ball i (u+1)) && decide (A.owner (A.ball i u) j = p) && t.incidence j x
  incidence_eq := by
    intro p x
    change _ ↔ ∃ j ∈ A.ball i (u+1), A.owner (A.ball i u) j = p ∧ x ∈ t.S.fiber j
    simp only [List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
      decide_eq_true_eq,t.incidence_eq,and_assoc]

theorem stage_width (hl : l+1 ≤ t.width^3) (hz : z.generators.length ≤ t.width^3) :
    (t.stageProblem A i u b z hp).width ≤ t.width^3 := by
  obtain ⟨hm,hs,_,hn,_⟩ := t.dimensions
  have h : t.width ≤ t.width^3 :=
    (pow_one t.width).symm.le.trans (Nat.pow_le_pow_right t.positive (by decide))
  have he : s+n+1 ≤ t.width^3 :=
    (show s+n+1 ≤ t.width+t.width by omega).trans
      ((Tables.Size.plus t.minWidth (Tables.Size.one (le_refl _)) (Tables.Size.one (le_refl _))).trans
        (Nat.pow_le_pow_right t.positive (by decide)))
  apply width_le _ (t.large.trans h) (hm.trans h) he hl (hn.trans h)
  · exact (t.current_length _ _).le.trans hz
  exact (t.marked_length _ _ hp).le.trans hz

def update (v : Answer (t.groupAt i z)) : Answer (t.S.isotropy i) :=
  Ordinary.Matching.Problem.translate z.rep
    (v.map (GeneratorCoset.project (t.groupAt i z).subtype))

theorem update_exact (hz : z.solutions = A.rooted t.S i u t.source b)
    (v : Answer (t.groupAt i z)) (hv : values v = (t.stageProblem A i u b z hp).solutions) :
    values (t.update i z v) = A.rooted t.S i (u+1) t.source b := by
  ext g
  rw [values,update,Ordinary.Matching.Problem.mem_translate,projected_solutions,
    A.next_iff _ _ _ _ _ hz]
  rw [← values,hv]
  rfl

theorem update_short {v : Answer (t.groupAt i z)} (h : Tables.Compact m v) :
    Tables.Compact m (t.update i z v) := by
  intro w hw
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hy
  simp only [GeneratorCoset.project,List.length_map]
  exact h _ hx

end GI.Faithful.Linked.Input
