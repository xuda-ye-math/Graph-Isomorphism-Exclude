module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Tree.Scan

@[expose] public section

/-!
# Data at a small root and the direct root test

The fields of the `smallRoot` branch of `TreeOutcome` are bundled in one
record. Before any operator or radical test, the handler tries the direct
simultaneous row test at the root deck. When all generator source tests
and the identity target test succeed, the deterministic lift to the root
deck has one leaf over each center, so it is a full relaxation with
`Common.Successful`. Only the failure of this test is left to the operator
and radical tests of the small root.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Position.Batches Ideals Aggregate

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}

/-- The data returned by the `smallRoot` branch of the tree scan over `A`. -/
structure SmallRoot (A : Demand P R x y d) (s C : ℕ) where
  deck : Deck G
  unit : UnitBase deck
  root : deck.J = centerStab A
  small : deck.size < 2 ^ (C * s)
  child : Demand P R x y d
  lin : child.Linear
  size : child.size = A.size
  proj : child.Index → deck.Index
  proj_eq : ∀ z g, proj (child.action.act z g) = deck.action.act (proj z) g
  proj_center : ∀ z, child.c z = deckCenter A deck (proj z)
  level : Level (vertex P R d).motion child.action child.c deck.action (deckCenter A deck)
  mem : ∀ y z, z ∈ level.mem y ↔ proj z = y
  k : ℕ
  card : ∀ y, (level.mem y).ncard = k
  width : k ≤ max 1 (s ^ 2) * 2 ^ (C * s)

namespace SmallRoot

variable {A : Demand P R x y d} {s C : ℕ} (S : SmallRoot A s C)

/-- The corresponding branch of the tree outcome. -/
def outcome (l : List G) : TreeOutcome A l s C :=
  .smallRoot S.deck S.unit S.root S.small S.child S.lin S.size S.proj S.proj_eq
    S.proj_center S.level S.mem S.k S.card S.width

/-- The direct simultaneous row test at the root deck. -/
def Passes (l : List G) : Prop :=
  (deckLevel A S.deck S.root.le).Successful A.rules l

variable (b : ∀ c : (vertex P R d).Center, IndexedBasis (ZMod p) (Corner c))
    (l : List G) (hl : listGroup l = ⊤) (h : S.Passes l)

/-- The root demand obtained from a successful direct test. -/
def lifted : Demand P R x y d :=
  liftDemandDet A b l hl S.deck S.root.le h

theorem lifted_linear (hlin : A.Linear) : (S.lifted b l hl h).Linear :=
  liftDemandDet_linear A b l hl S.deck S.root.le h hlin

theorem lifted_size : (S.lifted b l hl h).size = A.size :=
  liftDemandDet_size A b l hl S.deck S.root.le h

theorem lifted_injective : Function.Injective (S.lifted b l hl h).c :=
  deckCenter_injective A S.root

theorem lifted_successful : Common.Successful (S.lifted b l hl h).rules l :=
  liftDemandDet_common_successful A b l hl S.deck S.root.le h S.root

end SmallRoot

end GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
