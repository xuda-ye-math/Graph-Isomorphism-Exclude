module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Tree.Scan
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Budget

@[expose] public section

/-!
# Data at a failed large level

The fields of the `failedLarge` branch of `TreeOutcome` are bundled in one record. The
charge of the linear demand is kept in the quadratic form that survives the subfield step:
the count may be squared while the corner dimension is unchanged. With the explicit
threshold `largeLevelC` this gives the price of the delayed requests of the failed level,
whose orbit parameter is the integer eighth root of the number of parents.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Position.Batches Ideals Aggregate

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}

/-- The data returned by the `failedLarge` branch of the tree scan over `A`. -/
structure FailedLarge (A : Demand P R x y d) (l : List G) (s C : ℕ) where
  deck : Deck G
  unit : UnitBase deck
  below : deck.J ≤ centerStab A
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
  width : k ≤ max 1 (s ^ 2) * 2 ^ (8 * s)
  big : 2 ^ (C * s) ≤ deck.size
  pow7 : deck.size ^ 7 ≤ A.n ^ 8
  failed : ¬ level.Successful child.rules l

namespace FailedLarge

variable {A : Demand P R x y d} {l : List G} {s C : ℕ} (F : FailedLarge A l s C)

/-- The corresponding branch of the tree outcome. -/
def outcome : TreeOutcome A l s C :=
  .failedLarge F.deck F.unit F.below F.child F.lin F.size F.proj F.proj_eq
    F.proj_center F.level F.mem F.k F.card F.width F.big F.pow7 F.failed

end FailedLarge

/-- The quadratic charge of a demand whose count was squared at fixed corner dimension. -/
structure SquarePaid (A : Demand P R x y d) (s m : ℕ) : Prop where
  local_cost : A.size ≤ m
  total : ∃ n : ℕ, A.n ≤ n ^ 2 ∧ n * A.size ^ 2 ≤ 2 ^ (3 * s + 1) * m ^ 2

/-- A paid demand whose leaves were replaced by ordered pairs is charged quadratically. -/
theorem SquarePaid.of_paid {A B : Demand P R x y d} {s m : ℕ} (h : A.Paid s m)
    (count : B.n ≤ A.n ^ 2) (size : B.size = A.size) : SquarePaid B s m :=
  ⟨size.le.trans h.local_cost, A.n, count, size.symm ▸ h.total⟩

namespace FailedLarge

variable {A : Demand P R x y d} {l : List G} {s m : ℕ}
    (F : FailedLarge A l s largeLevelC)

/-- A failed large level has at least `256` parents. -/
theorem rows (hs : 1 ≤ s) : 256 ≤ F.deck.size :=
  large_level_rows hs F.big

/-- The orbit parameter of the requests of a failed large level is at least two. -/
theorem orbit (hs : 1 ≤ s) : 2 ≤ eighthRoot F.deck.size :=
  two_le_eighthRoot (F.rows hs)

/-- The cells of the table on the parents are counted by the orbit parameter. -/
theorem count (hs : 1 ≤ s) {c : ℕ} (hc : 32 ≤ c) :
    F.deck.size * F.deck.size ≤ eighthRoot F.deck.size ^ c :=
  eighthRoot_count (F.rows hs) hc

/-- The square bound of a request of prime-field dimension at most
`2 ^ (batchExpD * s + batchExpD0)` times the corner dimension. -/
theorem price (hs : 1 ≤ s) (h : SquarePaid A s m) {M : ℕ}
    (hM : M ≤ 2 ^ (batchExpD * s + batchExpD0) * A.size) :
    eighthRoot F.deck.size * M ^ 2 ≤ m ^ 2 := by
  obtain ⟨n, hn, ht⟩ := h.total
  exact large_level_wide_price hs ht hn F.pow7 hM F.big

end FailedLarge

end GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
