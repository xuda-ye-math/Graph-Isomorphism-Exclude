module

public import GITheory.Bound.Linked.Linkage
public import GITheory.Bound.Linked.Tags

@[expose] public section

/-!
# The partial problem for one round

The group consists of the current homogeneous candidates in the
root stabilizer. The new top is the image on the old top and root.
Its rows are parts, including unused parts with an empty fiber.
-/

namespace GI.Faithful.Linked.Parts

variable {G Q I X P C : Type*} [Group G] [Group Q] [DecidableEq P] [Fintype I]
    (S : System G Q I X) (A : Parts S.rows P) (i : I) (r : ℕ)
    (H : Subgroup (S.isotropy i))

structure Reached (a : X → C) : Prop where
  contains : ∀ g : S.isotropy i, S.top g.val = 1 →
    (∀ j ∈ A.ball i r, ∀ x ∈ S.fiber j, S.points.act x g.val = x) → g ∈ H
  preserves : ∀ g : H, S.top g.val.val = 1 →
    (∀ x ∈ S.fiber i, S.points.act x g.val.val = x) →
    ∀ j ∈ A.ball i r, S.holds a a j g.val.val

theorem initial (a : X → C) : A.Reached S i 0 ⊤ a where
  contains _ _ _ := Subgroup.mem_top _
  preserves g _ hf j hj x hx := by
    rw [ball,Finset.mem_singleton] at hj
    subst j
    exact congrArg a (hf x hx).symm

variable [DecidablePred (· ∈ S.fiber i)]

def stage : System H (S.Tags i H) P X where
  top := (S.tags i H).rangeRestrict
  rows := A.action.comap (S.forgetRoot i H)
  points := S.points.comap (S.inclusion i H)
  fiber p := {x | ∃ j ∈ A.ball i (r+1), A.owner (A.ball i r) j = p ∧ x ∈ S.fiber j}
  moves := by
    rintro g _ x ⟨j,hj,rfl,hx⟩
    have hi : S.rows.act i (S.top g.val.val) = i := g.val.property
    have hw := A.ball_move i j (r+1) (S.top g.val.val)
    have hp := A.owner_move i j r (S.top g.val.val)
    rw [hi] at hw hp
    exact ⟨_,hw.mpr hj,hp,S.moves _ j x hx⟩

abbrev roundMatches (a b : X → C) : Set H := (A.stage S i r H).solutions a b

theorem round_iff (a b : X → C) (g : H) :
    g ∈ A.roundMatches S i r H a b ↔
      ∀ j ∈ A.ball i (r+1), S.holds a b j g.val.val := by
  constructor
  · exact fun h j hj x hx => h _ x ⟨j,hj,rfl,hx⟩
  rintro h _ x ⟨j,hj,_,hx⟩
  exact h j hj x hx

theorem stage_class {d : ℕ} (hp : GammaHat d S.points.toPerm.range) :
    GammaHat d (A.stage S i r H).points.toPerm.range := by
  have h : (A.stage S i r H).points.toPerm.range ≤ S.points.toPerm.range := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val.val,rfl⟩
  exact GammaHat.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective _) hp

end GI.Faithful.Linked.Parts
