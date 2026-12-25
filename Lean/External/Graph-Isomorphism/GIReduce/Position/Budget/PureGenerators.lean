module

public import GITheory.Position.Budget.PureIndex
public import GIReduce.Position.Batches.Mixed.Presentation
public import GITheory.Table.Subset.Domain

@[expose] public section

/-!
# Computing generators for the pure permutation subgroup

Generate the supported group by stabilizing the outside anchors, then
use a single transversal for the local identities. The bound uses a
separate bit length at each position, without a factorial.
-/

namespace GI.Position.Batches.Mixed.Presentation

open Tables GI.FiniteAlgebra.Transport Module BudgetTest

variable {G X L P : Type} {ι F V C : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] [Group L] [Field F] [AddCommGroup V] [Module F V] [Ring C]
  [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {A : Layout G X ι} {η : L →* A.ambient} {t : ℕ} (R : Presentation A η P t)

variable (B : Finset X)

def listedDomain : Tables.Subset.Domain B where
  points := R.listed B
  full := R.listed_complete B
  distinct := by
    apply List.Nodup.of_map Subtype.val
    rw [listed,List.map_pmap]
    erw [List.pmap_eq_map (f := id),List.map_id]
    exact R.distinct.filter _

variable [Fintype P] [DecidableEq P] [DecidableEq G]

def batchTest : List (A.batch B) → A.batch B → Bool :=
  let := A.ambientEq
  Sift.fastMember (R.domain.action.comap (A.batch B).subtype) R.domain.points

theorem batchTest_spec : MembershipSpec (R.batchTest B) :=
  let := A.ambientEq
  Sift.fastMember_correct (R.domain.action.comap (A.batch B).subtype)
    (R.domain.restrict _ (A.batch B).subtype_injective).injective _ R.domain.complete

def localTest (g : A.batch B) := decide (∀ i : B, g.val.val.base i.val = 1)

theorem localTest_spec (g : A.batch B) :
    localTest B g ↔ g ∈ A.pureSub B := by
  rw [localTest,decide_eq_true_eq]
  exact (pureWithin_iff A.action B g).symm

variable (ℓ : X → ℕ) (hℓ : ∀ i, Nat.card (A.locals (A.color i)) ≤ 2^ℓ i)

def auxCap := 2^(∑ i ∈ B, ℓ i)

omit [DecidableEq G] [Fintype P] [DecidableEq P] in
include hℓ in
theorem auxCap_spec [Finite G] : (A.pureSub B).index ≤ auxCap B ℓ :=
  (A.pure_index B).trans (A.localProduct_le B ℓ hℓ)

def batchList := A.batchGenerators R.domain R.positions R.ambient R.complete R.ambient_top B

omit [DecidableEq G] in
theorem batchList_top : listGroup (R.batchList B) = ⊤ :=
  A.batchGenerators_top _ _ _ _ _ _

def auxList :=
  smallGenerators (A.pureSub B) (localTest B) (localTest_spec B) (R.batchList B) (auxCap B ℓ)

variable [Finite G]

include hℓ in
theorem auxList_spec :
    listGroup (R.auxList B ℓ) = A.pureSub B ∧
      (R.auxList B ℓ).length ≤ auxCap B ℓ * (2 * (R.batchList B).length) :=
  smallGenerators_spec _ _ _ _ _ (R.batchList_top B) (auxCap_spec B ℓ hℓ)

def auxiliaryGenerators : List (A.pure B) :=
  internalGenerators _ ((R.auxList B ℓ).map (A.batch B).subtype) (by
    rw [listGroup_map,(R.auxList_spec B ℓ hℓ).1,Layout.pureSub,pureWithin,
      Subgroup.map_comap_eq,Subgroup.subtype_range]
    exact inf_eq_right.mpr (pure_le A.action B))

theorem auxiliaryGenerators_top : listGroup (R.auxiliaryGenerators B ℓ hℓ) = ⊤ :=
  internalGenerators_top _ _ _

theorem auxiliaryGenerators_length :
    (R.auxiliaryGenerators B ℓ hℓ).length ≤ auxCap B ℓ * (2 * (R.batchList B).length) := by
  rw [auxiliaryGenerators,internalGenerators,List.length_pmap,List.length_map]
  exact (R.auxList_spec B ℓ hℓ).2

end GI.Position.Batches.Mixed.Presentation
