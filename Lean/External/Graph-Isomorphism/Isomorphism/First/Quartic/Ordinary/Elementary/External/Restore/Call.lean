module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Restore.Shorten

@[expose] public section

/-!
# The same correction routine for ordinary and relative chief tables
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Restore

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate GI.FiniteAlgebra.Transport Module

open GI.FiniteAlgebra.Dispatch GI.Tables

variable {p d m k n b : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {u : N.G →* Perm m} (v : Descent.View N u)
    {C : GI.Vector.Affine.Frame.Coordinate.Chart N} {i : Fin C.count} {F V : Type}
    [Field F] [DecidableEq F] [Finite F] [Algebra (ZMod p) F]
    [AddCommGroup V] [Module F V] (A : C.Action i F V)
    (e : Basis (Fin n) F V) (B : Basis (Fin k) (ZMod p) F) (x : N.VectorPair)
    (r : GI.FiniteAlgebra.Dispatch.Result (A.lines (A.π x.source) (A.π x.target)) 0 b)

def task : Task where
  d := d
  p := p
  P := P
  M := N
  m := m
  u := u
  view := v
  C := C
  i := i
  x := x
  F := F
  k := k
  B := B
  V := V
  n := n
  e := e
  A := A
  reply := r.answer
  valid := r.correct

theorem ordinary (hg : GammaHat d N.G) :
    Solvable.reply (task v A e B x r).act
      (shrink (C.numbered i hg) (task v A e B x r).answer) =
    Solvable.reply (u.comp (C.labels.stabilizer i).subtype)
      (A.entry e B x hg r).reply := by
  simp only [task,Task.answer,Task.act,Task.H,GI.Vector.Affine.Frame.Coordinate.Chart.Action.entry,
    GI.Vector.Affine.Frame.Coordinate.Chart.fromDispatch,
    GI.Vector.Affine.Frame.Coordinate.Chart.Action.recover]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Restore
