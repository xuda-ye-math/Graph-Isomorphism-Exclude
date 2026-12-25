module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Number
public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Over
public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Action

@[expose] public section

/-!
# Genuine stabilizer representations for numbered fourth-power coordinates

Use the working-field projections and evaluate them only on pure
powers. The coordinate action is taken on the entire quotient space,
which bounds its dimension without presuming that pure powers span it.
-/

noncomputable section

namespace GI.Vector.Coordinates.Family

open GI.FiniteAlgebra Module GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Affine.Frame.{0,0} p P d}
    {D : Type} [Field D] [Algebra N.powerBase.K D]
    (A : Family (N.actionOver D)) (hk : Fintype.card A.I ≤ N.dimension^132)

def projectionOver : Projection N :=
  Projection.over D hk A.numbered.labels A.numbered.W A.numbered.q A.numbered.joint
    (fun _ _ _ h => A.numbered.carry _ _ _ h)

abbrev chartOver := (A.projectionOver hk).chart

variable (i : Fin (Fintype.card A.I))

theorem chart_read (x : N.V) :
    (A.chartOver hk).read i x = A.q (A.numbering i) (N.powerOver D x) :=
  Projection.read_over D hk A.numbered.labels A.numbered.W A.numbered.q A.numbered.joint
    (fun _ _ _ h => A.numbered.carry _ _ _ h) i x

def actionOver : (A.chartOver hk).Action i D (A.W (A.numbering i)) where
  ρ := A.numbered.fixed i
  π v := A.q (A.numbering i) (N.powerOver D v)
  read_eq v w := by rw [A.chart_read,A.chart_read]; rfl
  equiv g v := ((A.numbered.fixed_eq (i := i) g (N.powerOver D v))).trans
    (congrArg (A.q (A.numbering i)) (N.actionOver_power D g.val v))

theorem action_eq (g : (A.chartOver hk).labels.stabilizer i) (v : A.W (A.numbering i)) :
    (A.actionOver hk i).ρ.act g v =
      (A.fixed (A.numbering i)).act (A.stabilizer A.numbering i g) v :=
  A.fixed_reindex A.numbering i g v

theorem dim_over (hs : N.action.Simple) (hn : 0 < N.dimension) :
    finrank D (A.W (A.numbering i)) ≤ N.dimension^4 := by
  have h := A.dimension (A.numbering i)
  rw [N.powerOver_dimension D hs hn] at h
  exact h.trans (Nat.pow_le_pow_left (N.action.weight_le.trans_eq N.dimension_eq.symm) _)

end GI.Vector.Coordinates.Family
