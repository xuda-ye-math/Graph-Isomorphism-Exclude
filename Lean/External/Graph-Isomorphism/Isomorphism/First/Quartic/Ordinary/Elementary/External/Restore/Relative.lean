module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Restore.Call
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Local

@[expose] public section

/-!
# The scalar correction on a relative chief table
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

/-- The relative result uses the original permutation cover even though
its composition bound is only imposed on the denoted linear group. -/
def numbered (C : GI.Vector.Affine.Frame.Coordinate.Chart N) (i : Fin C.count) :=
  (Fixed.Scope.stabilizer (GI.Vector.Homogeneous.Relative.presentation N) C.labels i).base

theorem relative :
    Solvable.reply (task v A e B x r).act
      (shrink (numbered C i) (task v A e B x r).answer) =
    Solvable.reply (u.comp (C.labels.stabilizer i).subtype)
      (C.relativeDispatch x i (A.recover e B x r)).reply := by
  simp only [task,Task.answer,Task.act,Task.H,numbered,
    GI.Vector.Affine.Frame.Coordinate.Chart.relativeDispatch,
    GI.Vector.Affine.Frame.Coordinate.Chart.Action.recover]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Restore
