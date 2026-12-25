module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Tree.Rows

@[expose] public section

/-!
# Bottom-up level scan and three-way synchronization tree outcome

Scanning the large levels `r ∈ [minLarge, treeDepth]` from the bottom up
identifies the highest failing large level (if any) and returns one of three
concrete outcomes:
- `rootSuccess`: `u ≥ 2^(C*s)` and every level up to the root succeeded,
  yielding a linear `Demand` with injective center map and `Common.Successful`;
- `failedLarge`: the first failing large level `r* ≥ minLarge` (`b ≥ 2^(C*s)`,
  `b^7 ≤ A.n^8`), returning its parent deck `D_parent`, its linear child demand
  `B_child` (`k ≤ max 1 (s^2) * 2^(8*s)` children per parent), the equivariant
  projection `proj`, and the failing `Synchronization.Level`;
- `smallRoot`: `u < 2^(C*s)` and all levels strictly below the root succeeded,
  returning the root deck `D_root` (`size < 2^(C*s)`), its linear child demand
  `B_child` (`k ≤ max 1 (s^2) * 2^(C*s)` children per center), and `proj`.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Position.Batches Ideals Aggregate

section OutcomeType

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}

/-- Three-way outcome of building the transitive covering tree over `A` and
scanning all large levels bottom-up with `Rows`. -/
inductive TreeOutcome (A : Demand P R x y d) (l : List G) (s C : ℕ) where
  | rootSuccess
      (B : Demand P R x y d)
      (lin : B.Linear)
      (size : B.size = A.size)
      (inj : Function.Injective B.c)
      (succ : Common.Successful B.rules l)
  | failedLarge
      (D_parent : Deck G)
      (h0p : UnitBase D_parent)
      (hJp : D_parent.J ≤ centerStab A)
      (B_child : Demand P R x y d)
      (lin : B_child.Linear)
      (size : B_child.size = A.size)
      (proj : B_child.Index → D_parent.Index)
      (proj_eq : ∀ z g, proj (B_child.action.act z g) = D_parent.action.act (proj z) g)
      (proj_center : ∀ z, B_child.c z = deckCenter A D_parent (proj z))
      (L : Level (vertex P R d).motion B_child.action B_child.c D_parent.action
        (deckCenter A D_parent))
      (hmem : ∀ y z, z ∈ L.mem y ↔ proj z = y)
      (k : ℕ)
      (hk_card : ∀ y, (L.mem y).ncard = k)
      (hk_le : k ≤ max 1 (s ^ 2) * 2 ^ (8 * s))
      (hbig : 2 ^ (C * s) ≤ D_parent.size)
      (hpow7 : D_parent.size ^ 7 ≤ A.n ^ 8)
      (hfail : ¬ L.Successful B_child.rules l)
  | smallRoot
      (D_root : Deck G)
      (h0r : UnitBase D_root)
      (hJr : D_root.J = centerStab A)
      (hsmall : D_root.size < 2 ^ (C * s))
      (B_child : Demand P R x y d)
      (lin : B_child.Linear)
      (size : B_child.size = A.size)
      (proj : B_child.Index → D_root.Index)
      (proj_eq : ∀ z g, proj (B_child.action.act z g) = D_root.action.act (proj z) g)
      (proj_center : ∀ z, B_child.c z = deckCenter A D_root (proj z))
      (L : Level (vertex P R d).motion B_child.action B_child.c D_root.action
        (deckCenter A D_root))
      (hmem : ∀ y z, z ∈ L.mem y ↔ proj z = y)
      (k : ℕ)
      (hk_card : ∀ y, (L.mem y).ncard = k)
      (hk_le : k ≤ max 1 (s ^ 2) * 2 ^ (C * s))

end OutcomeType

section BottomUpScan

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Finite G]
    [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand} {s : ℕ}
    (A : Demand P R x y d)
    (b : ∀ c : (vertex P R d).Center, IndexedBasis (ZMod p) (Corner c))
    (l : List G) (hl : listGroup l = ⊤)
    (u : G →* Equiv.Perm (Fin s)) (hi : Function.Injective u)
    (hs : 1 ≤ s) (C : ℕ) (hC : 8 ≤ C)

/-- Level `r` passes all generator source tests and the identity target test directly on `A`. -/
def levelPasses (r : ℕ) : Prop :=
  let S := treeState A l hl u hi C hC r
  (deckLevel A S.deck S.hH_le).Successful A.rules l

omit [Finite G] in
theorem levelThreshold_large {r : ℕ} (hmin : minLarge A s C ≤ r) :
    levelThreshold A s C r = 2 ^ (8 * s) := by
  unfold levelThreshold minLarge rootThreshold at *
  by_cases hr : r = 0
  · subst hr
    by_cases hsmall : (centerStab A).index < 2 ^ (C * s)
    · simp [hsmall] at hmin
    · simp [hsmall]
  · simp [hr]

theorem exists_failOffset
    (hmL : minLarge A s C ≤ (treeDepth A l hl u hi C hC hs).val)
    (hfail : ¬ levelPasses A l hl u hi C hC (minLarge A s C)) :
    ∃ k : ℕ, k < (treeDepth A l hl u hi C hC hs).val - minLarge A s C + 1 ∧
      ¬ levelPasses A l hl u hi C hC ((treeDepth A l hl u hi C hC hs).val - k) := by
  refine ⟨(treeDepth A l hl u hi C hC hs).val - minLarge A s C, Nat.lt_succ_self _, ?_⟩
  rw [Nat.sub_sub_self hmL]
  exact hfail

/-- Offset from `treeDepth` to the highest (bottom-most) failing large level. -/
def failOffset
    (hmL : minLarge A s C ≤ (treeDepth A l hl u hi C hC hs).val)
    (hfail : ¬ levelPasses A l hl u hi C hC (minLarge A s C)) :
    Fin ((treeDepth A l hl u hi C hC hs).val - minLarge A s C + 1) :=
  open Classical in
  ⟨Nat.find (exists_failOffset A l hl u hi hs C hC hmL hfail),
    (Nat.find_spec (exists_failOffset A l hl u hi hs C hC hmL hfail)).1⟩

/-- Index of the first (bottom-most) failing large level `r* ∈ [minLarge, treeDepth]`. -/
def failLevel
    (hmL : minLarge A s C ≤ (treeDepth A l hl u hi C hC hs).val)
    (hfail : ¬ levelPasses A l hl u hi C hC (minLarge A s C)) : ℕ :=
  (treeDepth A l hl u hi C hC hs).val - (failOffset A l hl u hi hs C hC hmL hfail).val

theorem failOffset_spec
    (hmL : minLarge A s C ≤ (treeDepth A l hl u hi C hC hs).val)
    (hfail : ¬ levelPasses A l hl u hi C hC (minLarge A s C)) :
    ¬ levelPasses A l hl u hi C hC (failLevel A l hl u hi hs C hC hmL hfail) := by
  classical
  exact (Nat.find_spec (exists_failOffset A l hl u hi hs C hC hmL hfail)).2

theorem failOffset_before
    (hmL : minLarge A s C ≤ (treeDepth A l hl u hi C hC hs).val)
    (hfail : ¬ levelPasses A l hl u hi C hC (minLarge A s C))
    (j : ℕ) (hj : j < (failOffset A l hl u hi hs C hC hmL hfail).val) :
    levelPasses A l hl u hi C hC ((treeDepth A l hl u hi C hC hs).val - j) := by
  classical
  have hlt : j < (treeDepth A l hl u hi C hC hs).val - minLarge A s C + 1 :=
    hj.trans (failOffset A l hl u hi hs C hC hmL hfail).isLt
  by_contra h
  exact Nat.find_min (exists_failOffset A l hl u hi hs C hC hmL hfail) hj ⟨hlt, h⟩

theorem failLevel_bounds
    (hmL : minLarge A s C ≤ (treeDepth A l hl u hi C hC hs).val)
    (hfail : ¬ levelPasses A l hl u hi C hC (minLarge A s C)) :
    minLarge A s C ≤ failLevel A l hl u hi hs C hC hmL hfail ∧
      failLevel A l hl u hi hs C hC hmL hfail ≤ (treeDepth A l hl u hi C hC hs).val := by
  have hlt := (failOffset A l hl u hi hs C hC hmL hfail).isLt
  dsimp only [failLevel]
  omega

theorem failLevel_succ_passes
    (hmL : minLarge A s C ≤ (treeDepth A l hl u hi C hC hs).val)
    (hfail : ¬ levelPasses A l hl u hi C hC (minLarge A s C))
    (hlt : failLevel A l hl u hi hs C hC hmL hfail < (treeDepth A l hl u hi C hC hs).val) :
    levelPasses A l hl u hi C hC (failLevel A l hl u hi hs C hC hmL hfail + 1) := by
  have hpos : 0 < (failOffset A l hl u hi hs C hC hmL hfail).val := by
    dsimp only [failLevel] at hlt
    omega
  have hpass := failOffset_before A l hl u hi hs C hC hmL hfail
    ((failOffset A l hl u hi hs C hC hmL hfail).val - 1) (Nat.sub_lt hpos Nat.zero_lt_one)
  have heq : (treeDepth A l hl u hi C hC hs).val -
      ((failOffset A l hl u hi hs C hC hmL hfail).val - 1) =
      failLevel A l hl u hi hs C hC hmL hfail + 1 := by
    dsimp only [failLevel]
    omega
  rwa [heq] at hpass

/-- Build the `failedLarge` outcome at `r* = failLevel`. -/
def buildFailedLarge (hlin : A.Linear)
    (hmL : minLarge A s C ≤ (treeDepth A l hl u hi C hC hs).val)
    (hfail : ¬ levelPasses A l hl u hi C hC (minLarge A s C)) :
    TreeOutcome A l s C :=
  let r := failLevel A l hl u hi hs C hC hmL hfail
  let S := treeState A l hl u hi C hC r
  have hbd := failLevel_bounds A l hl u hi hs C hC hmL hfail
  have hbig : 2 ^ (C * s) ≤ S.deck.size := by
    rw [S.deck_size]
    exact treeState_large_index A l hl u hi C hC hs hbd.1 hbd.2
  have hpow7 : S.deck.size ^ 7 ≤ A.n ^ 8 := by
    rw [S.deck_size]
    exact S.H_index_pow7
  have hrf : ¬ (deckLevel A S.deck S.hH_le).Successful A.rules l :=
    failOffset_spec A l hl u hi hs C hC hmL hfail
  if hbot : r = (treeDepth A l hl u hi C hC hs).val then
    let D_c := S.leafDeck
    let B_c := pullbackDemand A D_c S.K_le_leafStab
    let L := projLevel A S.leafDeck_unitBase S.deck_unitBase S.K_le_H S.hH_le
      (fun w => A.c (leafOf A D_c w))
      (fun w => (leafOf_center A D_c w).trans (deckCenter_proj A S.deck_unitBase S.hH_le w))
    .failedLarge S.deck S.deck_unitBase S.hH_le B_c
      (pullbackDemand_linear A D_c S.K_le_leafStab hlin)
      (pullbackDemand_size A D_c S.K_le_leafStab)
      (proj D_c S.deck)
      (proj_equivariant S.deck_unitBase S.K_le_H)
      (fun w => (leafOf_center A D_c w).trans (deckCenter_proj A S.deck_unitBase S.hH_le w))
      L (fun _ _ => Iff.rfl)
      (D_c.J.relIndex S.deck.J)
      (proj_fiber_ncard S.leafDeck_unitBase S.deck_unitBase S.K_le_H)
      (by
        change S.K.relIndex S.H ≤ max 1 (s ^ 2) * 2 ^ (8 * s)
        have hle := hbot ▸ treeDepth_t_le A l hl u hi C hC hs
        rw [levelThreshold_large A C hbd.1] at hle
        exact hle.trans (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))))
      hbig hpow7
      (fun h => hrf ((projLevel_pullback_successful_iff A l S.leafDeck_unitBase S.deck_unitBase
          S.K_le_H S.K_le_leafStab S.hH_le).mp h))
  else
    have hlt : r < (treeDepth A l hl u hi C hC hs).val := lt_of_le_of_ne hbd.2 hbot
    let S₁ := treeState A l hl u hi C hC (r + 1)
    have hsub : S₁.deck.J ≤ S.deck.J := treeState_H_le_succ A l hl u hi C hC r
    have hpass1 : (deckLevel A S₁.deck S₁.hH_le).Successful A.rules l :=
      failLevel_succ_passes A l hl u hi hs C hC hmL hfail hlt
    let B_c := liftDemandDet A b l hl S₁.deck S₁.hH_le hpass1
    let L := projLevel A S₁.deck_unitBase S.deck_unitBase hsub S.hH_le
      (deckCenter A S₁.deck) (deckCenter_proj A S.deck_unitBase S.hH_le)
    .failedLarge S.deck S.deck_unitBase S.hH_le B_c
      (liftDemandDet_linear A b l hl S₁.deck S₁.hH_le hpass1 hlin)
      (liftDemandDet_size A b l hl S₁.deck S₁.hH_le hpass1)
      (proj S₁.deck S.deck)
      (proj_equivariant S.deck_unitBase hsub)
      (deckCenter_proj A S.deck_unitBase S.hH_le)
      L (fun _ _ => Iff.rfl)
      (S₁.deck.J.relIndex S.deck.J)
      (proj_fiber_ncard S₁.deck_unitBase S.deck_unitBase hsub)
      (by
        have hbr := (treeState_branch_bounds A l hl u hi C hC hs hlt).2
        rwa [levelThreshold_large A C hbd.1] at hbr)
      hbig hpow7
      (fun h => hrf ((projLevel_lift_successful_iff A b l hl S₁.deck_unitBase S.deck_unitBase
          hsub S₁.hH_le S.hH_le hpass1).mp h))

/-- Build the `smallRoot` outcome when `u < 2^(C*s)` and all levels strictly below
the root succeeded. -/
def buildSmallRoot (hlin : A.Linear)
    (hsmall : (centerStab A).index < 2 ^ (C * s))
    (hpass_below : 1 ≤ (treeDepth A l hl u hi C hC hs).val →
      levelPasses A l hl u hi C hC 1) :
    TreeOutcome A l s C :=
  let S₀ := treeState A l hl u hi C hC 0
  have hsmall' : S₀.deck.size < 2 ^ (C * s) := by
    rw [S₀.deck_size]
    exact hsmall
  have hR0 : levelThreshold A s C 0 = 2 ^ (C * s) := by
    simp [levelThreshold, rootThreshold, hsmall]
  if h0 : (treeDepth A l hl u hi C hC hs).val = 0 then
    let D_c := S₀.leafDeck
    let B_c := pullbackDemand A D_c S₀.K_le_leafStab
    let L := projLevel A S₀.leafDeck_unitBase S₀.deck_unitBase S₀.K_le_H S₀.hH_le
      (fun w => A.c (leafOf A D_c w))
      (fun w => (leafOf_center A D_c w).trans (deckCenter_proj A S₀.deck_unitBase S₀.hH_le w))
    .smallRoot S₀.deck S₀.deck_unitBase rfl hsmall' B_c
      (pullbackDemand_linear A D_c S₀.K_le_leafStab hlin)
      (pullbackDemand_size A D_c S₀.K_le_leafStab)
      (proj D_c S₀.deck)
      (proj_equivariant S₀.deck_unitBase S₀.K_le_H)
      (fun w => (leafOf_center A D_c w).trans (deckCenter_proj A S₀.deck_unitBase S₀.hH_le w))
      L (fun _ _ => Iff.rfl)
      (D_c.J.relIndex S₀.deck.J)
      (proj_fiber_ncard S₀.leafDeck_unitBase S₀.deck_unitBase S₀.K_le_H)
      (by
        change S₀.K.relIndex S₀.H ≤ max 1 (s ^ 2) * 2 ^ (C * s)
        have hle := h0 ▸ treeDepth_t_le A l hl u hi C hC hs
        rw [hR0] at hle
        exact hle.trans (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))))
  else
    have hpos : 0 < (treeDepth A l hl u hi C hC hs).val := Nat.pos_of_ne_zero h0
    let S₁ := treeState A l hl u hi C hC 1
    have hsub : S₁.deck.J ≤ S₀.deck.J := treeState_H_le_succ A l hl u hi C hC 0
    have hpass1 : (deckLevel A S₁.deck S₁.hH_le).Successful A.rules l := hpass_below hpos
    let B_c := liftDemandDet A b l hl S₁.deck S₁.hH_le hpass1
    let L := projLevel A S₁.deck_unitBase S₀.deck_unitBase hsub S₀.hH_le
      (deckCenter A S₁.deck) (deckCenter_proj A S₀.deck_unitBase S₀.hH_le)
    .smallRoot S₀.deck S₀.deck_unitBase rfl hsmall' B_c
      (liftDemandDet_linear A b l hl S₁.deck S₁.hH_le hpass1 hlin)
      (liftDemandDet_size A b l hl S₁.deck S₁.hH_le hpass1)
      (proj S₁.deck S₀.deck)
      (proj_equivariant S₀.deck_unitBase hsub)
      (deckCenter_proj A S₀.deck_unitBase S₀.hH_le)
      L (fun _ _ => Iff.rfl)
      (S₁.deck.J.relIndex S₀.deck.J)
      (proj_fiber_ncard S₁.deck_unitBase S₀.deck_unitBase hsub)
      (by
        have hbr := (treeState_branch_bounds A l hl u hi C hC hs hpos).2
        rwa [hR0] at hbr)

open scoped Classical in
/-- Complete bottom-up synchronization tree scan returning one of the three
`TreeOutcome` branches. -/
def syncScan (hlin : A.Linear) : TreeOutcome A l s C :=
  if hsmall : (centerStab A).index < 2 ^ (C * s) then
    if h0 : (treeDepth A l hl u hi C hC hs).val = 0 then
      buildSmallRoot A b l hl u hi hs C hC hlin hsmall (fun h => by omega)
    else
      have hmL : minLarge A s C ≤ (treeDepth A l hl u hi C hC hs).val := by
        simp [minLarge, hsmall]
        omega
      if hpass1 : levelPasses A l hl u hi C hC 1 then
        buildSmallRoot A b l hl u hi hs C hC hlin hsmall (fun _ => hpass1)
      else
        have hfail : ¬ levelPasses A l hl u hi C hC (minLarge A s C) := by
          simpa [minLarge, hsmall] using hpass1
        buildFailedLarge A b l hl u hi hs C hC hlin hmL hfail
  else
    have hmL : minLarge A s C ≤ (treeDepth A l hl u hi C hC hs).val := by
      simp [minLarge, hsmall]
    if hpass0 : levelPasses A l hl u hi C hC 0 then
      let S₀ := treeState A l hl u hi C hC 0
      let B := liftDemandDet A b l hl S₀.deck S₀.hH_le hpass0
      .rootSuccess B
        (liftDemandDet_linear A b l hl S₀.deck S₀.hH_le hpass0 hlin)
        (liftDemandDet_size A b l hl S₀.deck S₀.hH_le hpass0)
        (deckCenter_injective A rfl)
        (liftDemandDet_common_successful A b l hl S₀.deck S₀.hH_le hpass0 rfl)
    else
      have hfail : ¬ levelPasses A l hl u hi C hC (minLarge A s C) := by
        simpa [minLarge, hsmall] using hpass0
      buildFailedLarge A b l hl u hi hs C hC hlin hmL hfail

end BottomUpScan

end GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
