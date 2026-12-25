module

public import GIMachine.First.Affine.Chart.Points
public import GIMachine.First.Affine.Chart.Number.Action
public import GIMachine.First.Affine.Chart.Orbit.Result
public import GIReduce.Table.Fixed.Estimates.Radical.Oriented

@[expose] public section

/-!
# Numbered columns in a row marking

The row and its stabilizer do not affect this branch. All points are
active. The parent of a point is its column, and its permutation is
the conjugation table of the chart evaluated on the inverse element.
-/

namespace GI.RAM.First.Affine.Single.Number

open Formula GI.Tables.Label GI.Tables.Label.Columns

variable {a : ℕ}

section Layer

variable (z : Chart.Job) (hs : z.Small a) {n : ℕ} (τ : RightAction z.x.P (Fin n))
    (hb : z.B.group ≤ τ.toPerm.ker) (p : Fin n)

noncomputable def marks : Marking z.x.P :=
  ((z.smallColumn hs).correct τ hb p z.hd).toMarking

theorem active : (marks z hs τ hb p).active = Finset.univ := rfl

theorem parent (i : z.w.Index) (u : Fin z.w.order) :
    (marks z hs τ hb p).layer.parent (tag i u) = i := column_tag i u

theorem point (g : z.x.P) (i : z.w.Index) (u : Fin z.w.order) :
    (marks z hs τ hb p).points.toPerm g (tag i u) =
      tag (z.destination i g⁻¹) (z.numbered (z.normalizer i g⁻¹) (z.fixed i g⁻¹) u) :=
  z.small_point hs i u g⁻¹

theorem cluster (g : z.x.P) (i : z.w.Index) :
    (marks z hs τ hb p).parents.toPerm g i = z.destination i g⁻¹ := by
  let M := marks z hs τ hb p
  let t := z.w.number 1
  have he : M.layer.parent (M.points.toPerm g (tag i t)) =
      M.parents.toPerm g (M.layer.parent (tag i t)) :=
    M.layer.respects _ g⁻¹
  unfold M at he
  rw [point, parent] at he
  exact he.symm.trans (parent z hs τ hb p _ _)

end Layer

variable {α : Type} {Γ : Context α} (z : α → Chart.Job) (hz : Chart.Seeded Γ z)
    (hs : ∀ i, (z i).Small a) (ho : Num Γ (fun i => (z i).w.order))

theorem orbit : Chart.OrbitComputer where
  reps := Chart.Orbit.reps
  index := Chart.Orbit.index

theorem numbered : Chart.NumberComputer where
  action := Chart.Number.action

include ho in
theorem parent_num :
    Num (Γ.bindFin fun i => (z i).w.reps.length * (z i).w.order)
      (fun j => (column j.2).val) := by
  let m := fun i => (z i).w.reps.length * (z i).w.order
  exact (Chart.coordinates (Γ := Γ.bindFin m)
    (m := fun j => (z j.1).w.reps.length) (n := fun j => (z j.1).w.order)
    Sigma.snd (ho.liftFin m) (Num.finIndex Γ m)).1

set_option maxHeartbeats 600000 in
include hz ho in
theorem move_num (g : ∀ i, (z i).x.P) (hg : Scan.Table Γ (fun i => (g i).val)) :
    Num (Γ.bindFin fun i => (z i).w.reps.length * (z i).w.order)
      (fun j => (((z j.1).smallColumn (hs j.1)).space.action.toPerm (g j.1) j.2).val) := by
  let m := fun i => (z i).w.reps.length * (z i).w.order
  exact Chart.small_value (Γ := Γ.bindFin m) orbit (fun j => z j.1) (hz.liftFin m) (fun j => (g j.1)⁻¹)
    ((hg.inv hz.data.size).liftFin m) numbered (fun j => hs j.1)
    (ho.liftFin m) Sigma.snd (Num.finIndex Γ m)

end GI.RAM.First.Affine.Single.Number
