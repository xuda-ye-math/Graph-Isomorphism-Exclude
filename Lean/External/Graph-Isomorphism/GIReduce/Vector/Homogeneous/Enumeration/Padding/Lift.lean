module

public import GIReduce.Vector.Homogeneous.Enumeration.Padding.Plan
public import GIReduce.Table.Fixed.Prefix.Descend

@[expose] public section

/-!
# Pulling a mixed marking to the cover

The marking is computed on the radical quotient and then read on the
subgroup presentation. The active labels are unchanged by the inert
points. All restrictions on the visible subgroup therefore still hold.
-/

namespace GI.Vector.Homogeneous.Terminal.Padding

open GI.Tables GI.Tables.Label GI.Tables.Fixed

variable {H P : Type} [Group H] [Group P] {k d s b n u : ℕ}
    (D : Projection k s b H P) (A : Marking P)

abbrev base := A.layer.comap D.project

abbrev tags (k u : ℕ) := max k u

abbrev padded (d u : ℕ) := layer (base D A) d (tags k u)

theorem pull (h : Mixed A.layer A.active d u) :
    Mixed (base D A) A.active d u :=
  fun j => (h j).imp_left fun a => (A.layer.local_order D.project j).trans a

theorem visible (u : ℕ) :
    D.project.ker ≤ (points (A.points.comap D.project) (A.parents.comap D.project)
      (tags k u)).toPerm.ker := by
  apply kernel
  · intro g hg
    apply (RightAction.ker_iff_fixed _ _).mpr
    intro i
    rw [RightAction.comap_act,MonoidHom.mem_ker.mp hg,A.points.act_one]
  intro g hg
  apply (RightAction.ker_iff_fixed _ _).mpr
  intro i
  rw [RightAction.comap_act,MonoidHom.mem_ker.mp hg,A.parents.act_one]

variable {B : Subgroup P} (τ : RightAction H (Fin n))
    (hb : B.comap D.project ≤ τ.toPerm.ker) {i : Fin n}

def lift (hk : d ≤ k) (h : Mixed A.layer A.active d u)
    (z : Restriction (D.descendRows τ hb) i A.layer A.active d u) :
    Restriction τ i (padded D A d u) (active A.m (tags k u) A.active) k u where
  mode := .mixed (mixed _ d _ hk (pull D A h))
  positive := (active_count _).symm ▸ z.positive
  stable := by
    apply preserves
    apply preserves_of_act
    intro g hg x hx
    exact z.stable.act_mem hx (g := D.project g) ((D.descend_act τ hb i g).trans hg)
  detect := by
    apply le_trans (fixes _)
    intro g hg
    rw [A.points.comap D.project |>.mem_atPoints] at hg
    exact (D.descend_act τ hb i g).symm.trans
      (z.detect (x := D.project g) ((A.points.mem_atPoints A.active _).mpr hg))

theorem choices (h : Mixed A.layer A.active d u) : Decisions (padded D A d u) d k :=
  decisions _ d _ (le_max_left _ _) (le_max_right _ _) (pull D A h)

end GI.Vector.Homogeneous.Terminal.Padding
