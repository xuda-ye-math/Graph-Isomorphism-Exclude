module

public import GIReduce.LogSquared.Positions.SpanRecover

@[expose] public section

/-!
# The span program calls only unshifted heavy product questions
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
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)


attribute [local instance] Atlas.rightModule Atlas.rightTower ambientEq
attribute [local instance] pointType
open GI.FiniteAlgebra.Transport
variable [Fintype ι] [DecidableEq G] {r : ℕ} (h : LinearLayout A w u r p)
    (s : List A.ambient) (B : Short A w u r)

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (R : Context F D.lifted.ambient V F) (U W : Submodule F V) (z : D.lifted.ambient)

def byProducts : Query (ProductSpan D R U) (R.SpanReply (batch D B.val) U W z) :=
  (spanPlan D h s B R U W z).substitute fun k =>
    .ask (backSpan D R W k) fun t => .done (restoreSpan D R U W k t)

theorem byProducts_count (service : ∀ T, ProductSpan D R U T) :
    ((byProducts D h s B R U W z).requests service).length ≤ 2^(extra*(r^2+(u+2))) := by
  rw [byProducts,Query.requests_substitute]
  simp only [Query.requests,← List.map_eq_flatMap,List.length_map]
  exact spanPlan_count D h s B R U W z _

end Chart

end Mixed
end GI.LogSquared.Positions
end

