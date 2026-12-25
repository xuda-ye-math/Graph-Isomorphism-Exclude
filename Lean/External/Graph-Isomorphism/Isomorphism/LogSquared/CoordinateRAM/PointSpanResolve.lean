module

public import GIReduce.LogSquared.Positions.SpanPlan

@[expose] public section

/-! # Resolve a product call before reading its heavy-core answer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X]
attribute [local instance] Atlas.rightModule Atlas.rightTower ambientEq
attribute [local instance] pointType
open GI.FiniteAlgebra.Transport
variable [Fintype ι] [DecidableEq G] {r : ℕ} (h : LinearLayout A w u r p)
    (s : List A.ambient) (B : Short A w u r)

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (R : Context F D.lifted.ambient V F) (U W : Submodule F V) (z : D.lifted.ambient)

theorem resolvedProducts (service : ∀ T, ProductSpan D R U T) :
    (byProducts D h s B R U W z).run service =
      (spanPlan D h s B R U W z).run (fun k =>
        restoreSpan D R U W k (service (backSpan D R W k))) := by
  rw [byProducts,Query.run_substitute]
  refine congrArg (fun f => (spanPlan D h s B R U W z).run f) ?_
  funext k
  rfl

end Chart
end Mixed
end GI.LogSquared.Positions
end
