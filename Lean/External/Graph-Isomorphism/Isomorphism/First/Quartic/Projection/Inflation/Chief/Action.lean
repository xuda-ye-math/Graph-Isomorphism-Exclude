module

public import GIMachine.First.Affine.Chart.Transport
public import GIReduce.Bound.Quartic.Inflation.Listed

@[expose] public section

/-!
# Local action in a numbered chief factor

A section of the original permutation group is enough for the
calculation. The conjugating element is read upstairs. Its destination
and an element normalizing the first factor determine every point.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Chief

open GI.Tables.Fixed GI.Tables.Label GI.Tables.Label.Columns GI.RAM.First.Affine.Chart
open GI.Faithful GI.Faithful.Layer

section Chart

variable {H : Type} [Group H] {d s : ℕ} (x : Joint.Section d s H)

abbrev degree := x.seed.reps.length * x.seed.order

def points : RightAction H (Fin (degree x)) :=
  letI := x.seed.number.decidableEq
  Factors.points (Transport.action x x.seed.split) (Joint.Sparse.marker x.seed.number)
    (Joint.Sparse.nontrivial x.seed.number) x.seed.number

theorem found (g : H) : ∃ j : x.seed.Index, x.seed.moved (x.seed.pos j) = x.seed.moved g := by
  obtain ⟨r,hr,he⟩ := x.seed.covers.2 g
  obtain ⟨i,rfl⟩ := List.get_of_mem hr
  exact ⟨i,he⟩

def dest (i : x.seed.Index) (g : H) := (found x (x.seed.pos i * g)).choose

theorem moved (i : x.seed.Index) (g : H) :
    x.seed.moved (x.seed.pos (dest x i g)) = x.seed.moved (x.seed.pos i * g) :=
  (found x (x.seed.pos i * g)).choose_spec

def normalizer (i : x.seed.Index) (g : H) :=
  x.seed.pos i * g * (x.seed.pos (dest x i g))⁻¹

theorem fixed (i : x.seed.Index) (g : H) :
    x.seed.moved (normalizer x i g) = x.seed.T :=
  Transport.fixes x.seed i _ g (moved x i g)

theorem action_point (i : x.seed.Index) (u : Fin x.seed.order) (g : H) :
    (points x).act (tag i u) g =
      tag (dest x i g) (x.seed.number.permCongr
        (Transport.turn x.seed (normalizer x i g) (fixed x i g)).toEquiv u) := by
  let := x.seed.number.decidableEq
  let δ := Transport.action x x.seed.split
  let t := Joint.Sparse.marker x.seed.number
  have ht := Joint.Sparse.nontrivial x.seed.number
  have h := Transport.target x.seed (MulEquiv.refl _) x.seed.split
    (Transport.split_insert x.seed) t ht i (dest x i g) g (moved x i g)
  have hm := Transport.transport x.seed (MulEquiv.refl _) x.seed.split
    (Transport.split_insert x.seed) t ht i (dest x i g) g (moved x i g)
  change Factors.move δ t x.seed.number g (tag i u) = _
  rw [Factors.move,column_tag,point_tag]
  change tag (Factors.target δ t i g)
    (x.seed.number (Factors.transport δ t ht i g (x.seed.number.symm u))) = _
  rw [h,hm]
  rfl

end Chart

theorem projected {d : ℕ} {J : TopBase d} {B U : Slice J} (w : PerfectStep B U)
    (g : J.cover.group) :
    (points w.context).toPerm g = (GI.Quartic.Inflation.action w).act (B.cover.project g) := by
  rfl

end GI.RAM.QuarticProjection.Inflation.Chief
