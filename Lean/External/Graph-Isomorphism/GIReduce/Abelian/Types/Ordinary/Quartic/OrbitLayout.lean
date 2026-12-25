module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Orbit
public import GIReduce.Abelian.Types.Ordinary.Quartic.OrbitConjugate
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Width

@[expose] public section

/-!
# Orbit layout and transport on the actual permutation chart

The top has its own block. A marker and the local points for each
orbit are owned by the corresponding row.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (w : q.leaf.job.Seed) (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f)
    (ha : ¬ q.topOnly F)

open GI.Bound GI.Abelian.Preliminary GI.FiniteAlgebra.Transport

theorem orbit_view :
    (q.orbitPresentation F w).view.ρ.toPerm = (q.OrbitCover F w).subtype :=
  RightAction.toPerm_ofPerm _

def orbitLayout : (q.orbitPresentation F w).Layout where
  owner := Wreath.chartOwner F.degree (w.orbitLayer (q.gamma F)).count
    (w.orbitWidth (q.gamma F) (q.orbitBase F w))
  slots := withEmpty.comp ((q.orbitRows F w).action.toPerm.comp (q.orbitRead F w))
  equivariant g y := by
    obtain ⟨z,rfl⟩ := (q.orbitAction F w).rangeRestrict_surjective g
    rw [q.orbit_view,MonoidHom.comp_apply,MonoidHom.comp_apply,q.orbitRead_apply]
    exact Wreath.chartOwner_move
      ((q.top F).range.subtype ((q.orbitRows F w).outer z))
      (w.orbitBlocks (q.gamma F) (q.orbitBase F w) (q.orbitProjection F) z) y
  trivial := by
    intro g hg
    change q.orbitRead F w g = 1 at hg
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.comp_apply,hg,map_one,map_one]
  fixed _ := rfl

theorem orbit_bounded : (q.orbitLayout F w).Bounded (q.orbitDegree F w) F.degree :=
  (q.orbitLayout F w).bounded _

theorem orbit_top_width : F.degree ≤ q.orbitDegree F w :=
  Nat.le_add_right _ _

end GI.Faithful.Ordinary.Elementary.Task
