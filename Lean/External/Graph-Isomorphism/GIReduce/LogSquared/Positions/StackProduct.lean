module

public import GIReduce.LogSquared.Positions.StackSolve
public import GIReduce.LogSquared.Positions.SpanTotal

@[expose] public section

/-!
# One fixed projective label action for all heavy subspace comparisons
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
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

def productAction : ProjectiveRight F (HeavyProduct D) V :=
  (D.context M).action.comap ((heavyCore D).subtype.comp (coordinates D).symm.toMonoidHom)

omit [DecidableEq G] [Fintype ι] in
theorem product_one (v : V) : (productAction D M).act 1 v = v := by
  change (D.context M).action.act
    (((heavyCore D).subtype.comp (coordinates D).symm.toMonoidHom) 1) v = v
  rw [map_one,(D.context M).one]

variable [DecidableEq F] (cyclic : Stack.Cyclic (productAction D M) n)

def stackProduct (U W : Submodule F V) : ProductSpan D (D.context M) U W :=
  let r := Stack.solve (productAction D M) b cyclic U W
  ⟨r.answer,r.sound,r.short⟩

def stackService (r : ℕ) : ProductSolver D M x r :=
  fun B W => stackProduct D M b cyclic (spaceAt D (D.context M) x B) W

end Chart

end Mixed
end GI.LogSquared.Positions
end

