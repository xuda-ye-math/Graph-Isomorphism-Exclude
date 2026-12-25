module

public import GIReduce.Vector.Affine.Assembly.Match
public import GITheory.Table.Fixed.OrbitLayer

@[expose] public section

/-!
# The orbits of the top kernel on a perfect seed

Use the generator list to number the orbits on the factor labels. Keep
one factor from each orbit so that the existing factor transporters give
transporters on the orbit set without searching the ambient group.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal]

def orbitLayer : Tables.Fixed.OrbitLayer w.rowAction (listGroup s) :=
  Tables.Fixed.OrbitLayer.build w.rowAction s rfl

abbrev Orbit := Fin (w.orbitLayer s).count

def orbitOf (i : w.Index) : w.Orbit s := (w.orbitLayer s).layer.parent (w.index i)

def orbitRep (O : w.Orbit s) : w.Index := w.index.symm ((w.orbitLayer s).child O)

theorem orbitRep_spec (O : w.Orbit s) : w.orbitOf s (w.orbitRep s O) = O := by
  rw [orbitOf,orbitRep,w.index.apply_symm_apply]
  exact (w.orbitLayer s).child_parent O

theorem row_move (i : w.Index) (g : N.G) :
    w.rowAction.act (w.index i) g = w.index (w.labels.act i g) := by
  apply w.index.symm.injective
  rw [w.rowAction_eq,w.index.symm_apply_apply,w.index.symm_apply_apply]

theorem orbit_eq (i j : w.Index) :
    w.orbitOf s i = w.orbitOf s j ↔ ∃ g ∈ listGroup s, w.labels.act i g = j := by
  rw [orbitOf,orbitOf,(w.orbitLayer s).same]
  simp only [w.row_move,w.index.injective.eq_iff]

theorem orbit_move (i : w.Index) (g : N.G) :
    w.orbitOf s (w.labels.act i g) = (w.orbitLayer s).action.act (w.orbitOf s i) g := by
  rw [orbitOf,← w.row_move]
  exact (w.orbitLayer s).layer.respects _ _

theorem orbit_fixed (O : w.Orbit s) {g : N.G} (hg : g ∈ listGroup s) :
    (w.orbitLayer s).action.act O g = O :=
  ((w.orbitLayer s).action.ker_iff_fixed _).mp ((w.orbitLayer s).kernel hg) O

def orbitSend (O O' : w.Orbit s) : N.G := w.send (w.orbitRep s O) (w.orbitRep s O')

theorem orbitSend_spec (O O' : w.Orbit s) :
    (w.orbitLayer s).action.act O (w.orbitSend s O O') = O' := by
  have h := w.orbit_move s (w.orbitRep s O) (w.orbitSend s O O')
  rw [orbitSend,w.send_spec,w.orbitRep_spec,w.orbitRep_spec] at h
  exact h.symm

theorem orbit_count (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) :
    (w.orbitLayer s).count ≤ N.dimension :=
  (w.orbitLayer s).count_le.trans (w.row_bound hs hn)

end GI.Vector.Affine.Job.Seed
