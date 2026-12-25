module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Slices
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Layout
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Marks
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Program

@[expose] public section

/-!
# The mixed restriction on an ordered orbit

Only the original marked points are active. Extra points force long
clusters into the listed branch at the degree of the cover. This
changes neither the projection nor the original marked stabilizer.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open Labelled.Subsets (Place Permit RunsAt)
open GI.Vector.Homogeneous.Terminal


namespace Point

variable (b : Point)

def problem : Labelled.Problem where
  x := b.z.x
  hd := b.z.hd
  H := b.z.H
  S := b.z.S
  n := b.marks.n
  m := b.marks.m
  k := b.n
  u := b.width
  ρ := b.marks.points
  σ := b.marks.parents
  τ := b.τ
  P := b.marks.layer
  i := b.p
  A := b.marks.active
  z := Row.Enumeration.restriction b.z.D b.y.hd b.z.hk b.y.aut b.y.z b.τ b.hb b.p
  c := b.c
  B := b.limit
  area := b.area
  small := b.small

abbrev command : b.z.place.Cmd :=
  Row.Enumeration.orbit b.z.D b.z.S b.z.rate b.z.t b.y.hd b.z.hk b.y.aut b.y.z
    b.τ b.hb b.p b.c

theorem worker : b.command = Query.charge
    (((Prefix.majorant b.z.rate Row.Enumeration.familyExponent).eval (Scales.mk b.y.d).P
      (b.z.t.measure b.z.R)) ^ 40) b.problem.worker := rfl

theorem requests : b.z.place.log b.command = b.z.place.log b.problem.worker := by
  rw [worker]
  exact (Abelian.charged b.z.place b.problem.worker _).1

theorem response : b.z.place.out b.command = b.problem.reply := by
  rw [worker]
  exact (Abelian.charged b.z.place b.problem.worker _).2

end Point

namespace Board

variable (b : Board) (hk : b.z.kernel ≤ b.τ.toPerm.ker)

def atPoint (i : Fin b.n) : Point where
  toBoard := b.slice i
  hb := OrbitSolver.kernel b.z.S b.τ hk i
  p := OrbitSolver.first b.z.S b.τ i

abbrev one (i : Fin b.n) : b.z.place.Cmd := (b.atPoint hk i).command

end Board

end GI.Quartic.TableRAM.Lifted.Cover
