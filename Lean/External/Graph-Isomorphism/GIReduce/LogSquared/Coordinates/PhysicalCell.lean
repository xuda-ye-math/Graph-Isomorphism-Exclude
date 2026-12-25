module

public import GIReduce.LogSquared.Coordinates.RowMover

@[expose] public section

/-! # Raw cell data after the physical label search -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)

open GI.Vector.Affine.Frame GI.FiniteAlgebra.Transport
omit [Nontrivial N.V] in
private theorem entry {F : Type} [Field F] [Algebra N.powerBase.K F]
    (A : GI.Vector.Coordinates.Family (N.actionOver F)) (x : N.VectorPair)
    {b : ℕ} (L : MatchTable.Local (N := N) A b) (i j : Fin (Fintype.card A.I)) :
    (MatchTable.input A x L).cell i j =
      (MatchTable.mover A i j).bind (fun g =>
        (Coordinate.compress N (Dispatch.Result.shift (A.numbered.labels.stabilizer i).subtype g
          (L (Coordinate.Chart.back x g) i).answer)).data) := by
  change (MatchTable.solve A x i j L).reply.data = _
  unfold MatchTable.solve
  split <;> rename_i he <;> (conv_rhs => rw [he]) <;> rfl


omit [Nontrivial N.V] in
def shifted {F : Type} [Field F] [Algebra N.powerBase.K F]
    (A : GI.Vector.Coordinates.Family (N.actionOver F)) (x : N.VectorPair)
    {b : ℕ} (L : MatchTable.Local (N := N) A b) (i : Fin (Fintype.card A.I)) (g : N.G) : N.Raw :=
  Dispatch.Result.shift (A.numbered.labels.stabilizer i).subtype g
    (L (Coordinate.Chart.back x g) i).answer

omit [Nontrivial N.V] in
theorem ordered_cell {F : Type} [Field F] [Algebra N.powerBase.K F]
    (A : GI.Vector.Coordinates.Family (N.actionOver F)) (x : N.VectorPair)
    {b : ℕ} (L : MatchTable.Local (N := N) A b)
    {m : ℕ} (e : Fin m ≃ Fin (Fintype.card A.I)) (i j : Fin m) :
    (Ordered.input (MatchTable.input A x L) e).cell i j =
      (Ordered.mover (Ordered.action (MatchTable.input A x L) e) N.gens i j).bind
        (fun g => (Coordinate.compress N (shifted A x L (e i) g)).data) := by
  have eq : Ordered.mover (Ordered.action (MatchTable.input A x L) e) N.gens i j =
      MatchTable.mover A (e i) (e j) :=
    Ordered.finds (MatchTable.input A x L) e _ _ _
  exact (entry A x L (e i) (e j)).trans (congrArg (fun o : Option N.G => o.bind
    (fun g => (Coordinate.compress N (shifted A x L (e i) g)).data)) eq.symm)

end GI.LogSquared.Coordinates.Native
end
