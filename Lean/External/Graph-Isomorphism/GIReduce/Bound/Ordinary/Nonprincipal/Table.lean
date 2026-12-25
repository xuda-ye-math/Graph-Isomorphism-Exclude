module

public import GIReduce.Bound.Ordinary.Nonprincipal.Step
public import GIReduce.Bound.Ordinary.Nonprincipal.Quota
public import GIReduce.Bound.Ordinary.Linked.Validate
public import GIReduce.Bound.Ordinary.Elementary.Permit

@[expose] public section

/-!
# The projected table on the given top

The actual top permutations and their chosen lifts determine the row
action. Shorten each projected cell and check compatibility by sifting
before constructing an input, so arbitrary raw replies are permitted.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)

open GI.Tables GI.FiniteAlgebra.Transport

def orbitProjection : GI.Abelian.Types.Projection (q.Γ F) (q.top F).range where
  π := (q.top F).rangeRestrict
  kernel := (q.top F).ker_rangeRestrict.trans (q.gamma_generated F).symm
  lift := q.liftTop F
  right_inv := q.liftTop_exact F

def orbitNumbered (he : F.Exact) : Numbered d F.degree (q.top F).range where
  action := (q.top F).range.subtype
  injective := (q.top F).range.subtype_injective
  gens := q.leaf.frame.gens.map (q.top F).rangeRestrict
  generated := by
    rw [listGroup_map,q.leaf.frame.generated,Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr (q.top F).rangeRestrict_surjective
  classBound := q.top_class F he

abbrev OrbitRows := w.Orbit (q.gamma F)
abbrev OrbitGrid := q.OrbitRows F w → q.OrbitRows F w → q.leaf.frame.Raw

def orbitBase : q.OrbitRows F w := w.orbitOf (q.gamma F) (w.label 1)

def orbitRows := w.orbitMatrix (q.gamma F) (q.orbitProjection F)

variable (he : F.Exact) (u : q.OrbitGrid F w)

def orbitProjectCell (i j : q.OrbitRows F w) : Tables.Answer (q.top F).range :=
  shrink (q.orbitNumbered F he) ((u i j).map (GeneratorCoset.project (q.top F).rangeRestrict))

theorem orbitProjectCell_short (i j : q.OrbitRows F w) :
    Compact F.degree (q.orbitProjectCell F w he u i j) := shrink_compact _ _

theorem orbitProjectCell_exact (hu : (q.orbitRows F w).Exact u) :
    entries (q.orbitProjectCell F w he u) = (q.orbitRows F w).projected := by
  funext i j
  rw [entries,orbitProjectCell,shrink_exact,projected_solutions,hu]
  rfl

def orbitValid := Linked.validate (q.orbitNumbered F he) (q.orbitRows F w).action
  (q.orbitProjectCell F w he u)

theorem orbitValid_of_exact (hu : (q.orbitRows F w).Exact u) :
    q.orbitValid F w he u = true := by
  rw [orbitValid,Linked.validate_iff,q.orbitProjectCell_exact F w he u hu]
  exact (q.orbitRows F w).projected_compatible

def orbitChecked (h : q.orbitValid F w he u = true) :=
  Linked.checked (q.orbitNumbered F he) (q.orbitRows F w).action (q.orbitProjectCell F w he u) h

theorem orbitChecked_exact (h : q.orbitValid F w he u = true) (hu : (q.orbitRows F w).Exact u) :
    (q.orbitChecked F w he u h).solutions = Matches (q.orbitRows F w).action
      (q.orbitRows F w).projected :=
  congrArg (Matches (q.orbitRows F w).action) (q.orbitProjectCell_exact F w he u hu)

end GI.Faithful.Ordinary.Elementary.Task
