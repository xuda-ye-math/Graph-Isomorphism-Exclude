module

public import GIReduce.LogSquared.Positions.FieldSolver
public import GIReduce.LogSquared.Positions.LightService
public import Isomorphism.SingleExponential.Projection.Installed

@[expose] public section

/-!
# The scalar reduction with the prime-field span solver installed

Each projected light comparison uses weighted vector transport. Its pure
span queries pass through conjugation and scalar restriction to the same
faithful permutation group. Only the independent heavy product remains
a solver parameter. This is a statement about the answer, not a RAM bound.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Positions.Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] [DecidableEq G] [Fintype ι]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel A F V) {r n : ℕ} (h : LinearLayout A w u r p) (main : CFSG)
    (s : List A.ambient) (b : Basis (Fin n) F V) (x y : V)

variable (solver : ProductSolver D M x r)
    [Finite F] [DecidableEq F] {c e : ℕ} [Fact c.Prime] [Algebra (ZMod c) F]
    (field : Basis (Fin e) (ZMod c) F)

def fromHeavy : (D.node M h s b x y).Result :=
  fromWeighted D M h main s b x y solver field
    (SpanField.extend field (GI.SingleExponential.installedSolver c))

theorem fromHeavy_exact :
    let z := fromHeavy D M h main s b x y solver field
    GI.FiniteAlgebra.Transport.answers z.answer = (D.node M h s b x y).solutions ∧ BudgetTest.Short z.answer :=
  ⟨(fromHeavy D M h main s b x y solver field).sound,
    (fromHeavy D M h main s b x y solver field).short⟩

end Chart
end GI.LogSquared.Positions.Mixed
end
