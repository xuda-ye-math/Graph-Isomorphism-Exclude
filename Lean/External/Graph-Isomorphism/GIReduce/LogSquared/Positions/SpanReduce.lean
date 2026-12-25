module

public import GIReduce.LogSquared.Positions.SpanCore
public import GIReduce.Position.Budget.SpanPlan

@[expose] public section

/-!
# All span comparisons reduce to the same heavy subgroup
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

def spanPlan : Query (R.SpanReply (heavyCore D) U W) (R.SpanReply (batch D B.val) U W z) :=
  let d := (D.presentation h s).domain.restrict (batch D B.val).subtype
    (batch D B.val).subtype_injective
  let _ := Finite.of_injective _ d.injective
  R.auxiliary _ U W z _ (core_le D B)
    (GI.Sift.fastMember d.action d.points)
    (GI.Sift.fastMember_correct d.action d.injective d.points d.complete)
    (idleLight D (batch D B.val).subtype) (core_test D B) (batchList D h s B)
    (2^(extra*(r^2+(u+2)))) (batchList_top D h s B) (core_index D h B)

theorem spanPlan_count (g : ∀ k, R.SpanReply (heavyCore D) U W k) :
    ((spanPlan D h s B R U W z).requests g).length ≤ 2^(extra*(r^2+(u+2))) := by
  unfold spanPlan
  exact R.auxiliary_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Chart

end Mixed
end GI.LogSquared.Positions
end

