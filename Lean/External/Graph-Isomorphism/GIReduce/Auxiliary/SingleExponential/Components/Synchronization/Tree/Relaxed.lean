module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Tree.Scan
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Batch.Relax

@[expose] public section

/-!
# The relaxed scan of the covering tree

A linear demand lying below a deck is converted to arrows, and the relaxed
demand on the arrow indices is tested on the nodes of the deck. Every exact
pass is a relaxed pass. A relaxed success lifts to a linear demand on the deck,
which lies below the next deck of the tree. Starting from the pulled back
leaves at the bottom the scan therefore proceeds upward with relaxed cosets
until a relaxed test fails at a large level, the root succeeds, or a small root
is reached. The scan is a structural recursion on the number of levels that
remain, and it makes at most one test per level.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Subfields
open GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Ideals Aggregate Module MulOpposite

section BelowSec

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}

/-- A linear demand whose leaves lie equivariantly below the nodes of a deck. -/
structure Below (A : Demand P R x y d) (D : Deck G) where
  child : Demand P R x y d
  lin : child.Linear
  size : child.size = A.size
  proj : child.Index → D.Index
  proj_eq : ∀ z g, proj (child.action.act z g) = D.action.act (proj z) g
  proj_center : ∀ z, child.c z = deckCenter A D (proj z)
  surj : Function.Surjective proj
  k : ℕ
  card : ∀ y, {z | proj z = y}.ncard = k

/-- The pulled back leaves of a demand below a deck. -/
def Below.leaf (A : Demand P R x y d) (hlin : A.Linear) {D₀ D : Deck G}
    (hK : D₀.J ≤ leafStab A) (h0 : UnitBase D₀) (h1 : UnitBase D) (hsub : D₀.J ≤ D.J)
    (hJ : D.J ≤ centerStab A) : Below A D where
  child := pullbackDemand A D₀ hK
  lin := pullbackDemand_linear A D₀ hK hlin
  size := pullbackDemand_size A D₀ hK
  proj := Tree.proj D₀ D
  proj_eq := proj_equivariant h1 hsub
  proj_center w := (leafOf_center A D₀ w).trans (deckCenter_proj A h1 hJ w)
  surj := proj_surjective h0 h1 hsub
  k := D₀.J.relIndex D.J
  card := proj_fiber_ncard h0 h1 hsub

namespace Below

variable [∀ i : (vertex P R d).Center, IsSimpleRing (Corner i)]
    {A : Demand P R x y d} {D : Deck G} (B : Below A D) (hJ : D.J ≤ centerStab A)

omit [∀ i : (vertex P R d).Center, IsSimpleRing (Corner i)] in
/-- The level of the leaves of the child demand over the nodes of the deck. -/
def level : Level (vertex P R d).motion B.child.action B.child.c D.action (deckCenter A D) where
  equiv := deckCenter_equivariant A hJ
  mem y := {z | B.proj z = y}
  nonempty y := B.surj y
  fiber y z hz := (B.proj_center z).trans (congrArg (deckCenter A D) hz)
  act_mem y g z hz := by
    change B.proj (B.child.action.act z g) = D.action.act y g
    rw [B.proj_eq]
    exact congrArg (D.action.act · g) hz

/-- The relaxed demand on the arrow indices of the child demand. -/
abbrev relaxed : Demand P R x y d := arrowDemand B.child B.lin

/-- The level of the arrow indices over the nodes of the deck. -/
def arrowLevel :
    Level (vertex P R d).motion B.relaxed.action B.relaxed.c D.action (deckCenter A D) where
  equiv := deckCenter_equivariant A hJ
  mem y := {i | B.proj (arrowLeaf B.child B.lin i) = y}
  nonempty y := by
    obtain ⟨z, hz⟩ := B.surj y
    obtain ⟨i, hi⟩ := arrowLeaf_surjective B.child B.lin z
    exact ⟨i, (congrArg B.proj hi).trans hz⟩
  fiber y i hi := (B.proj_center _).trans (congrArg (deckCenter A D) hi)
  act_mem y g i hi := by
    exact ((congrArg B.proj (arrowLeaf_act B.child B.lin i g)).trans (B.proj_eq _ g)).trans
      (congrArg (D.action.act · g) hi)

/-- The relaxed test of the deck: the arrow comparisons of all generators and of the
identity target pass with one center map at every node. -/
def Relaxed (l : List G) : Prop :=
  (B.arrowLevel hJ).Successful B.relaxed.rules l

/-- Every exact pass is a relaxed pass. -/
theorem relaxed_of_exact {l : List G} (h : (B.level hJ).Successful B.child.rules l) :
    B.Relaxed hJ l where
  source y g hg := by
    obtain ⟨u, hu⟩ := h.source y g hg
    exact ⟨u, fun i hi => arrowDemand_S B.child B.lin i g _ (hu _ hi)⟩
  target y := by
    obtain ⟨v, hv⟩ := h.target y
    exact ⟨v, fun i hi => arrowDemand_T B.child B.lin i 1 _ (hv _ hi)⟩

variable {l : List G} (hl : listGroup l = ⊤) (hs : B.Relaxed hJ l)

/-- The relaxed demand on the nodes of the deck after a relaxed success. -/
def lift : Demand P R x y d :=
  liftDemand (List.length_pos_of_mem (D.complete (QuotientGroup.mk 1))) D.action D.trans
    (deckCenter A D) B.relaxed (B.arrowLevel hJ) hl hs

theorem lift_linear : (B.lift hJ hl hs).Linear := by
  change ∀ j : D.Index, Subalgebra.center (ZMod p) (Corner (deckCenter A D j)) ≤
    (B.arrowLevel hJ).nodeAlg B.relaxed.rules j
  intro j a ha
  refine (mem_joint B.relaxed.rules _ ((B.arrowLevel hJ).fiber j) a).mpr ?_
  intro i hi
  apply arrowDemand_linear B.child B.lin i
  rw [Subalgebra.mem_center_iff (R := ZMod p)] at ha ⊢
  intro c
  have h1 := ha (eqAlg (F := ZMod p) ((B.arrowLevel hJ).fiber j i hi) c)
  have h2 := congrArg (eqAlg (F := ZMod p) ((B.arrowLevel hJ).fiber j i hi).symm) h1
  rw [map_mul, map_mul, eqAlg_symm_apply] at h2
  exact h2

theorem lift_size : (B.lift hJ hl hs).size = A.size := by
  obtain ⟨i, hi⟩ := (B.arrowLevel hJ).nonempty (B.lift hJ hl hs).first
  change finrank (ZMod p) (Corner (deckCenter A D (B.lift hJ hl hs).first)) = A.size
  rw [← (B.arrowLevel hJ).fiber _ i hi]
  exact (B.relaxed.common i).trans ((arrowDemand_size B.child B.lin).trans B.size)

/-- At the root the relaxed demand has a common witness for every generator. -/
theorem lift_common (hroot : D.J = centerStab A) :
    Common.Successful (B.lift hJ hl hs).rules l :=
  ⟨injective_exists_target (B.lift hJ hl hs).rules (deckCenter_injective A hroot),
    fun j => injective_exists_source (B.lift hJ hl hs).rules
      (deckCenter_injective A hroot) (l.get j)⟩

/-- After a relaxed success the lifted demand lies below the next deck. -/
def next {D₂ : Deck G} (h0 : UnitBase D) (h2 : UnitBase D₂) (hsub : D.J ≤ D₂.J)
    (hJ₂ : D₂.J ≤ centerStab A) : Below A D₂ where
  child := B.lift hJ hl hs
  lin := B.lift_linear hJ hl hs
  size := B.lift_size hJ hl hs
  proj := Tree.proj D D₂
  proj_eq := proj_equivariant h2 hsub
  proj_center := deckCenter_proj A h2 hJ₂
  surj := proj_surjective h0 h2 hsub
  k := D.J.relIndex D₂.J
  card := proj_fiber_ncard h0 h2 hsub

end Below

end BelowSec

section RelaxedScan

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Finite G]
    [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand} {s : ℕ}
    [∀ i : (vertex P R d).Center, IsSimpleRing (Corner i)]

/-- The outcome of the relaxed scan. -/
inductive RelaxedOutcome (A : Demand P R x y d) (l : List G) (s C : ℕ) where
  | root
      (B : Demand P R x y d)
      (lin : B.Linear)
      (size : B.size = A.size)
      (inj : Function.Injective B.c)
      (succ : Common.Successful B.rules l)
  | failed
      (D : Deck G)
      (unit : UnitBase D)
      (hJ : D.J ≤ centerStab A)
      (B : Below A D)
      (width : B.k ≤ max 1 (s ^ 2) * 2 ^ (8 * s))
      (big : 2 ^ (C * s) ≤ D.size)
      (pow7 : D.size ^ 7 ≤ A.n ^ 8)
      (fail : ¬ B.Relaxed hJ l)
  | small
      (D : Deck G)
      (unit : UnitBase D)
      (hJ : D.J = centerStab A)
      (hsmall : D.size < 2 ^ (C * s))
      (B : Below A D)
      (width : B.k ≤ max 1 (s ^ 2) * 2 ^ (C * s))

variable (A : Demand P R x y d) (l : List G) (hl : listGroup l = ⊤)
    (u : G →* Equiv.Perm (Fin s)) (hi : Function.Injective u)
    (hs : 1 ≤ s) (C : ℕ) (hC : 8 ≤ C)

omit [Finite G] [∀ i : (vertex P R d).Center, IsSimpleRing (Corner i)] in
theorem minLarge_le_one : minLarge A s C ≤ 1 := by
  unfold minLarge
  split_ifs <;> omega

open scoped Classical in
/-- The relaxed scan from level `r` upward, for a demand below the deck of level `r`. -/
def relaxedFrom : (r : ℕ) → r ≤ (treeDepth A l hl u hi C hC hs).val →
    (B : Below A (treeState A l hl u hi C hC r).deck) →
    B.k ≤ max 1 (s ^ 2) * levelThreshold A s C r → RelaxedOutcome A l s C
  | 0, _, B, hk =>
    if hsmall : (centerStab A).index < 2 ^ (C * s) then
      .small (treeState A l hl u hi C hC 0).deck (treeState A l hl u hi C hC 0).deck_unitBase rfl
        (by
          rw [(treeState A l hl u hi C hC 0).deck_size]
          exact hsmall) B
        (by
          have hR0 : levelThreshold A s C 0 = 2 ^ (C * s) := by
            simp [levelThreshold, rootThreshold, hsmall]
          rwa [hR0] at hk)
    else
      have hmin : minLarge A s C ≤ 0 := by simp [minLarge, hsmall]
      if hp : B.Relaxed (treeState A l hl u hi C hC 0).hH_le l then
        .root (B.lift _ hl hp) (B.lift_linear _ hl hp) (B.lift_size _ hl hp)
          (deckCenter_injective A rfl) (B.lift_common _ hl hp rfl)
      else
        .failed (treeState A l hl u hi C hC 0).deck
          (treeState A l hl u hi C hC 0).deck_unitBase
          (treeState A l hl u hi C hC 0).hH_le B
          (by rwa [levelThreshold_large A C hmin] at hk)
          (by
            rw [(treeState A l hl u hi C hC 0).deck_size]
            exact treeState_large_index A l hl u hi C hC hs hmin (Nat.zero_le _))
          (by
            rw [(treeState A l hl u hi C hC 0).deck_size]
            exact (treeState A l hl u hi C hC 0).H_index_pow7)
          hp
  | r + 1, hr, B, hk =>
    if hp : B.Relaxed (treeState A l hl u hi C hC (r + 1)).hH_le l then
      relaxedFrom r (Nat.le_of_succ_le hr)
        (B.next _ hl hp (treeState A l hl u hi C hC (r + 1)).deck_unitBase
          (treeState A l hl u hi C hC r).deck_unitBase
          (treeState_H_le_succ A l hl u hi C hC r) (treeState A l hl u hi C hC r).hH_le)
        (treeState_branch_bounds A l hl u hi C hC hs (Nat.lt_of_succ_le hr)).2
    else
      .failed (treeState A l hl u hi C hC (r + 1)).deck
        (treeState A l hl u hi C hC (r + 1)).deck_unitBase
        (treeState A l hl u hi C hC (r + 1)).hH_le B
        (by
          have hT : levelThreshold A s C (r + 1) = 2 ^ (8 * s) := by simp [levelThreshold]
          rwa [hT] at hk)
        (by
          rw [(treeState A l hl u hi C hC (r + 1)).deck_size]
          exact treeState_large_index A l hl u hi C hC hs
            ((minLarge_le_one A C).trans (Nat.succ_le_succ (Nat.zero_le r))) hr)
        (by
          rw [(treeState A l hl u hi C hC (r + 1)).deck_size]
          exact (treeState A l hl u hi C hC (r + 1)).H_index_pow7)
        hp

open scoped Classical in
/-- The number of relaxed tests made by the scan from level `r` upward. -/
def relaxedTests : (r : ℕ) → r ≤ (treeDepth A l hl u hi C hC hs).val →
    (B : Below A (treeState A l hl u hi C hC r).deck) → ℕ
  | 0, _, _ => if (centerStab A).index < 2 ^ (C * s) then 0 else 1
  | r + 1, hr, B =>
    if hp : B.Relaxed (treeState A l hl u hi C hC (r + 1)).hH_le l then
      relaxedTests r (Nat.le_of_succ_le hr)
        (B.next _ hl hp (treeState A l hl u hi C hC (r + 1)).deck_unitBase
          (treeState A l hl u hi C hC r).deck_unitBase
          (treeState_H_le_succ A l hl u hi C hC r) (treeState A l hl u hi C hC r).hH_le) + 1
    else 1

/-- Termination measure: from level `r` the scan makes at most one test for each of the
`r + 1` levels that remain. -/
theorem relaxedTests_le : ∀ (r : ℕ) (hr : r ≤ (treeDepth A l hl u hi C hC hs).val)
    (B : Below A (treeState A l hl u hi C hC r).deck),
    relaxedTests A l hl u hi hs C hC r hr B ≤ r + 1
  | 0, _, _ => by
    unfold relaxedTests
    split_ifs <;> omega
  | r + 1, hr, B => by
    unfold relaxedTests
    split_ifs with hp
    · exact Nat.succ_le_succ (relaxedTests_le r _ _)
    · omega

/-- The demand at the bottom of the tree: the pulled back leaves below the last deck. -/
def bottom (hlin : A.Linear) :
    Below A (treeState A l hl u hi C hC (treeDepth A l hl u hi C hC hs).val).deck :=
  Below.leaf A hlin
    (treeState A l hl u hi C hC (treeDepth A l hl u hi C hC hs).val).K_le_leafStab
    (treeState A l hl u hi C hC (treeDepth A l hl u hi C hC hs).val).leafDeck_unitBase
    (treeState A l hl u hi C hC (treeDepth A l hl u hi C hC hs).val).deck_unitBase
    (treeState A l hl u hi C hC (treeDepth A l hl u hi C hC hs).val).K_le_H
    (treeState A l hl u hi C hC (treeDepth A l hl u hi C hC hs).val).hH_le

/-- The relaxed scan of the whole tree, from the bottom level to the root. -/
def relaxedScan (hlin : A.Linear) : RelaxedOutcome A l s C :=
  relaxedFrom A l hl u hi hs C hC (treeDepth A l hl u hi C hC hs).val le_rfl
    (bottom A l hl u hi hs C hC hlin)
    ((treeDepth_t_le A l hl u hi C hC hs).trans
      (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))))

/-- The whole relaxed scan makes fewer relaxed tests than the demand has leaves, plus one. -/
theorem relaxedScan_tests_le (hlin : A.Linear) :
    relaxedTests A l hl u hi hs C hC (treeDepth A l hl u hi C hC hs).val le_rfl
      (bottom A l hl u hi hs C hC hlin) ≤ A.n :=
  (relaxedTests_le A l hl u hi hs C hC _ _ _).trans (treeDepth A l hl u hi C hC hs).isLt

end RelaxedScan

end GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
