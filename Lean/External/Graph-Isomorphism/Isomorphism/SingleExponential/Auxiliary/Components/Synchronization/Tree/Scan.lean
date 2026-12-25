module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Tree.Scan
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.State
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Rows

@[expose] public section

/-!
# Physical dispatch for the transitive covering tree and bottom-up level scan

Replays `syncScan` as a `TreeDispatched` decision tree from `Listed Γ q d A`
and the single-exponential budget `2 ^ |X|`:
- `rootSuccess`: delivers `Listed` on the root demand (`Linear`, injective
  center map, `Common.Successful`),
- `failedLarge`: delivers `CoverRAM.Display` of `D_parent` (`size ≥ 2^(C*s)`,
  `size^7 ≤ A.n^8`), `Listed` of `B_child` (`Linear`, `k ≤ max 1 (s^2) * 2^(8*s)`
  children per parent), and `ProjMap` for the equivariant projection `proj`,
- `smallRoot`: delivers `CoverRAM.Display` of `D_root` (`size < 2^(C*s)`),
  `Listed` of `B_child` (`Linear`, `k ≤ max 1 (s^2) * 2^(C*s)` children per
  center), and `ProjMap` for `proj`.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate

section DispatchDef

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}

/-- Physical elimination tree for `TreeOutcome`: branches only on observable bits
and exposes `Listed`, `CoverRAM.Display`, and `ProjMap` at each terminal outcome. -/
def TreeDispatched (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (d : Hand) (A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d)
    (C : ℕ) (z : ∀ i, TreeOutcome (A i) (q i).gens (Fintype.card (X i)) C) : Prop :=
  ∀ Q : ∀ {β : Type}, (β → α) → Prop,
    (∀ {β : Type} (g : β → α) (P : β → Prop), Num (Γ.reindex g) (fun i => bit (P i)) →
      Q (g ∘ (@Subtype.val β P)) → Q (g ∘ (@Subtype.val β fun i => ¬P i)) → Q g) →
    (∀ {β : Type} (g : β → α)
        (B : ∀ i, Demand (q (g i)).P (q (g i)).R (q (g i)).x.val (q (g i)).y.val d)
        (lin : ∀ i, (B i).Linear)
        (size : ∀ i, (B i).size = (A (g i)).size)
        (inj : ∀ i, Function.Injective (B i).c)
        (succ : ∀ i, Common.Successful (B i).rules (q (g i)).gens),
      (∀ i, z (g i) = .rootSuccess (B i) (lin i) (size i) (inj i) (succ i)) →
      Listed (Γ.reindex g) (fun i => q (g i)) d B → Q g) →
    (∀ {β : Type} (g : β → α)
        (D_parent : ∀ i, Deck (G (g i)))
        (h0p : ∀ i, UnitBase (D_parent i))
        (hJp : ∀ i, (D_parent i).J ≤ centerStab (A (g i)))
        (B_child : ∀ i, Demand (q (g i)).P (q (g i)).R (q (g i)).x.val (q (g i)).y.val d)
        (lin : ∀ i, (B_child i).Linear)
        (size : ∀ i, (B_child i).size = (A (g i)).size)
        (proj : ∀ i, (B_child i).Index → (D_parent i).Index)
        (proj_eq : ∀ i x h', proj i ((B_child i).action.act x h') =
          (D_parent i).action.act (proj i x) h')
        (proj_center : ∀ i x, (B_child i).c x = deckCenter (A (g i)) (D_parent i) (proj i x))
        (L : ∀ i, Level ((q (g i)).side d).motion (B_child i).action (B_child i).c
          (D_parent i).action (deckCenter (A (g i)) (D_parent i)))
        (hmem : ∀ i y x, x ∈ (L i).mem y ↔ proj i x = y)
        (k : β → ℕ)
        (hk_card : ∀ i y, ((L i).mem y).ncard = k i)
        (hk_le : ∀ i, k i ≤ max 1 (Fintype.card (X (g i)) ^ 2) *
          2 ^ (8 * Fintype.card (X (g i))))
        (hbig : ∀ i, 2 ^ (C * Fintype.card (X (g i))) ≤ (D_parent i).size)
        (hpow7 : ∀ i, (D_parent i).size ^ 7 ≤ (A (g i)).n ^ 8)
        (hfail : ∀ i, ¬ (L i).Successful (B_child i).rules (q (g i)).gens),
      (∀ i, z (g i) = .failedLarge (D_parent i) (h0p i) (hJp i) (B_child i) (lin i) (size i)
        (proj i) (proj_eq i) (proj_center i) (L i) (hmem i) (k i) (hk_card i) (hk_le i)
        (hbig i) (hpow7 i) (hfail i)) →
      CoverRAM.Display (Γ.reindex g) (fun i => (q (g i)).u) D_parent →
      Listed (Γ.reindex g) (fun i => q (g i)) d B_child →
      ProjMap (Γ.reindex g) proj →
      Q g) →
    (∀ {β : Type} (g : β → α)
        (D_root : ∀ i, Deck (G (g i)))
        (h0r : ∀ i, UnitBase (D_root i))
        (hJr : ∀ i, (D_root i).J = centerStab (A (g i)))
        (hsmall : ∀ i, (D_root i).size < 2 ^ (C * Fintype.card (X (g i))))
        (B_child : ∀ i, Demand (q (g i)).P (q (g i)).R (q (g i)).x.val (q (g i)).y.val d)
        (lin : ∀ i, (B_child i).Linear)
        (size : ∀ i, (B_child i).size = (A (g i)).size)
        (proj : ∀ i, (B_child i).Index → (D_root i).Index)
        (proj_eq : ∀ i x h', proj i ((B_child i).action.act x h') =
          (D_root i).action.act (proj i x) h')
        (proj_center : ∀ i x, (B_child i).c x = deckCenter (A (g i)) (D_root i) (proj i x))
        (L : ∀ i, Level ((q (g i)).side d).motion (B_child i).action (B_child i).c
          (D_root i).action (deckCenter (A (g i)) (D_root i)))
        (hmem : ∀ i y x, x ∈ (L i).mem y ↔ proj i x = y)
        (k : β → ℕ)
        (hk_card : ∀ i y, ((L i).mem y).ncard = k i)
        (hk_le : ∀ i, k i ≤ max 1 (Fintype.card (X (g i)) ^ 2) *
          2 ^ (C * Fintype.card (X (g i)))),
      (∀ i, z (g i) = .smallRoot (D_root i) (h0r i) (hJr i) (hsmall i) (B_child i) (lin i) (size i)
        (proj i) (proj_eq i) (proj_center i) (L i) (hmem i) (k i) (hk_card i) (hk_le i)) →
      CoverRAM.Display (Γ.reindex g) (fun i => (q (g i)).u) D_root →
      Listed (Γ.reindex g) (fun i => q (g i)) d B_child →
      ProjMap (Γ.reindex g) proj →
      Q g) →
    Q id

namespace TreeDispatched

variable {C : ℕ} {z t : ∀ i, TreeOutcome (A i) (q i).gens (Fintype.card (X i)) C}

theorem congr (h : TreeDispatched Γ q d A C z) (e : ∀ i, z i = t i) :
    TreeDispatched Γ q d A C t :=
  funext e ▸ h

theorem rootSuccess
    (B : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d)
    (lin : ∀ i, (B i).Linear)
    (size : ∀ i, (B i).size = (A i).size)
    (inj : ∀ i, Function.Injective (B i).c)
    (succ : ∀ i, Common.Successful (B i).rules (q i).gens)
    (hB : Listed Γ q d B) :
    TreeDispatched Γ q d A C (fun i => .rootSuccess (B i) (lin i) (size i) (inj i) (succ i)) :=
  fun _ _ r _ _ => r id B lin size inj succ (fun _ => rfl) hB

theorem failedLarge
    (D_parent : ∀ i, Deck (G i))
    (h0p : ∀ i, UnitBase (D_parent i))
    (hJp : ∀ i, (D_parent i).J ≤ centerStab (A i))
    (B_child : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d)
    (lin : ∀ i, (B_child i).Linear)
    (size : ∀ i, (B_child i).size = (A i).size)
    (proj : ∀ i, (B_child i).Index → (D_parent i).Index)
    (proj_eq : ∀ i x h', proj i ((B_child i).action.act x h') =
      (D_parent i).action.act (proj i x) h')
    (proj_center : ∀ i x, (B_child i).c x = deckCenter (A i) (D_parent i) (proj i x))
    (L : ∀ i, Level ((q i).side d).motion (B_child i).action (B_child i).c
      (D_parent i).action (deckCenter (A i) (D_parent i)))
    (hmem : ∀ i y x, x ∈ (L i).mem y ↔ proj i x = y)
    (k : α → ℕ)
    (hk_card : ∀ i y, ((L i).mem y).ncard = k i)
    (hk_le : ∀ i, k i ≤ max 1 (Fintype.card (X i) ^ 2) * 2 ^ (8 * Fintype.card (X i)))
    (hbig : ∀ i, 2 ^ (C * Fintype.card (X i)) ≤ (D_parent i).size)
    (hpow7 : ∀ i, (D_parent i).size ^ 7 ≤ (A i).n ^ 8)
    (hfail : ∀ i, ¬ (L i).Successful (B_child i).rules (q i).gens)
    (hD : CoverRAM.Display Γ (fun i => (q i).u) D_parent)
    (hB : Listed Γ q d B_child)
    (hP : ProjMap Γ proj) :
    TreeDispatched Γ q d A C
      (fun i => .failedLarge (D_parent i) (h0p i) (hJp i) (B_child i) (lin i) (size i)
        (proj i) (proj_eq i) (proj_center i) (L i) (hmem i) (k i) (hk_card i) (hk_le i)
        (hbig i) (hpow7 i) (hfail i)) :=
  fun _ _ _ r _ => r id D_parent h0p hJp B_child lin size proj proj_eq proj_center L hmem
    k hk_card hk_le hbig hpow7 hfail (fun _ => rfl) hD hB hP

theorem smallRoot
    (D_root : ∀ i, Deck (G i))
    (h0r : ∀ i, UnitBase (D_root i))
    (hJr : ∀ i, (D_root i).J = centerStab (A i))
    (hsmall : ∀ i, (D_root i).size < 2 ^ (C * Fintype.card (X i)))
    (B_child : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d)
    (lin : ∀ i, (B_child i).Linear)
    (size : ∀ i, (B_child i).size = (A i).size)
    (proj : ∀ i, (B_child i).Index → (D_root i).Index)
    (proj_eq : ∀ i x h', proj i ((B_child i).action.act x h') =
      (D_root i).action.act (proj i x) h')
    (proj_center : ∀ i x, (B_child i).c x = deckCenter (A i) (D_root i) (proj i x))
    (L : ∀ i, Level ((q i).side d).motion (B_child i).action (B_child i).c
      (D_root i).action (deckCenter (A i) (D_root i)))
    (hmem : ∀ i y x, x ∈ (L i).mem y ↔ proj i x = y)
    (k : α → ℕ)
    (hk_card : ∀ i y, ((L i).mem y).ncard = k i)
    (hk_le : ∀ i, k i ≤ max 1 (Fintype.card (X i) ^ 2) * 2 ^ (C * Fintype.card (X i)))
    (hD : CoverRAM.Display Γ (fun i => (q i).u) D_root)
    (hB : Listed Γ q d B_child)
    (hP : ProjMap Γ proj) :
    TreeDispatched Γ q d A C
      (fun i => .smallRoot (D_root i) (h0r i) (hJr i) (hsmall i) (B_child i) (lin i) (size i)
        (proj i) (proj_eq i) (proj_center i) (L i) (hmem i) (k i) (hk_card i) (hk_le i)) :=
  fun _ _ _ _ r => r id D_root h0r hJr hsmall B_child lin size proj proj_eq proj_center L hmem
    k hk_card hk_le (fun _ => rfl) hD hB hP

theorem branch (P : α → Prop) (h : Num Γ (fun i => bit (P i)))
    (left : TreeDispatched (Γ.reindex (@Subtype.val α P))
      (fun i => q i.val) d (fun i => A i.val) C (fun i => z i.val))
    (right : TreeDispatched (Γ.reindex (@Subtype.val α fun i => ¬P i))
      (fun i => q i.val) d (fun i => A i.val) C (fun i => z i.val)) :
    TreeDispatched Γ q d A C z := by
  intro Q split rs fl sr
  have sub (P' : α → Prop)
      (k : TreeDispatched (Γ.reindex (@Subtype.val α P'))
        (fun i => q i.val) d (fun i => A i.val) C (fun i => z i.val)) :
      Q (@Subtype.val α P') := by
    let e := @Subtype.val α P'
    exact k (fun g => Q (e ∘ g)) (fun g => split (e ∘ g))
      (fun g => rs (e ∘ g)) (fun g => fl (e ∘ g)) (fun g => sr (e ∘ g))
  exact split id P h (sub _ left) (sub _ right)

end TreeDispatched

end DispatchDef

section ScanRAM

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}

/-- Observable bit for `levelPasses r` at any observable level `r`. -/
theorem levelPassesBit (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (C : ℕ) (hC : 8 ≤ C)
    (r : α → ℕ) (hr : Num Γ r) :
    Num Γ (fun i => bit
      (levelPasses (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC (r i))) :=
  deckLevelSuccessfulBit h (treeDeckDisplay h hb C hC r hr)
    (fun i => (treeState (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC (r i)).hH_le)

omit [∀ i, Finite (G i)] in
/-- Observable smallest large level index `minLarge A s C`. -/
theorem minLargeNum (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i))) (C : ℕ) :
    Num Γ (fun i => minLarge (A i) (Fintype.card (X i)) C) :=
  (rootCentersNum h).iteLt (expBudgetNum hb C) (Num.const Γ 1) (Num.const Γ 0)

/-- Locate `failOffset` bottom-up via `firstFin`. -/
theorem failOffsetNum (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (hs : ∀ i, 1 ≤ Fintype.card (X i)) (C : ℕ) (hC : 8 ≤ C)
    (hmL : ∀ i, minLarge (A i) (Fintype.card (X i)) C ≤
      (treeDepth (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC (hs i)).val)
    (hfail : ∀ i, ¬ levelPasses (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC
      (minLarge (A i) (Fintype.card (X i)) C)) :
    Num Γ (fun i => (failOffset (A i) (q i).gens (q i).top (q i).u (q i).faithful (hs i) C hC
      (hmL i) (hfail i)).val) := by
  have hdepth := treeDepthNum h hb hs C hC
  have hmin := minLargeNum h hb C
  let span := fun i =>
    (treeDepth (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC (hs i)).val -
      minLarge (A i) (Fintype.card (X i)) C + 1
  have hspan : Num Γ span := (hdepth.sub hmin).add (Num.const Γ 1)
  have hpass := levelPassesBit (h.liftFin span) (hb.liftFin span) C hC
    (fun z => (treeDepth (A z.1) (q z.1).gens (q z.1).top (q z.1).u (q z.1).faithful
      C hC (hs z.1)).val - z.2.val)
    ((hdepth.liftFin span).sub (Num.finIndex Γ span))
  exact firstFin
    (p := fun i (k : Fin (span i)) =>
      ¬ levelPasses (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC
        ((treeDepth (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC (hs i)).val - k.val))
    hspan (bit_not hpass)
    (fun i => failOffset (A i) (q i).gens (q i).top (q i).u (q i).faithful (hs i) C hC
      (hmL i) (hfail i))
    (fun i => failOffset_spec (A i) (q i).gens (q i).top (q i).u (q i).faithful (hs i) C hC
      (hmL i) (hfail i))
    (fun i j hj => not_not.mpr (failOffset_before (A i) (q i).gens (q i).top (q i).u (q i).faithful
      (hs i) C hC (hmL i) (hfail i) j.val hj))

/-- Observable bottom-most failing large level `failLevel`. -/
theorem failLevelNum (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (hs : ∀ i, 1 ≤ Fintype.card (X i)) (C : ℕ) (hC : 8 ≤ C)
    (hmL : ∀ i, minLarge (A i) (Fintype.card (X i)) C ≤
      (treeDepth (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC (hs i)).val)
    (hfail : ∀ i, ¬ levelPasses (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC
      (minLarge (A i) (Fintype.card (X i)) C)) :
    Num Γ (fun i => failLevel (A i) (q i).gens (q i).top (q i).u (q i).faithful (hs i) C hC
      (hmL i) (hfail i)) :=
  (treeDepthNum h hb hs C hC).sub (failOffsetNum h hb hs C hC hmL hfail)

/-- Physical dispatch of `buildFailedLarge`. -/
theorem buildFailedLarge_dispatched (h : Listed Γ q d A)
    (hlin : ∀ i, (A i).Linear)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (hs : ∀ i, 1 ≤ Fintype.card (X i)) (C : ℕ) (hC : 8 ≤ C)
    (hmL : ∀ i, minLarge (A i) (Fintype.card (X i)) C ≤
      (treeDepth (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC (hs i)).val)
    (hfail : ∀ i, ¬ levelPasses (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC
      (minLarge (A i) (Fintype.card (X i)) C)) :
    TreeDispatched Γ q d A C
      (fun i => buildFailedLarge (A i) ((q i).localBasis d) (q i).gens (q i).top
        (q i).u (q i).faithful (hs i) C hC (hlin i) (hmL i) (hfail i)) := by
  have hdepth := treeDepthNum h hb hs C hC
  have hr := failLevelNum h hb hs C hC hmL hfail
  let P : α → Prop := fun i =>
    failLevel (A i) (q i).gens (q i).top (q i).u (q i).faithful (hs i) C hC (hmL i) (hfail i) =
      (treeDepth (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC (hs i)).val
  apply TreeDispatched.branch P (First.Quartic.LabelScheme.bit_eq_num hr hdepth)
  · let e := @Subtype.val α P
    have h' := h.reindex e
    have hb' := hb.reindex e
    have hr' := hr.reindex e
    have hDp := treeDeckDisplay h' hb' C hC
      (fun i => failLevel (A (e i)) (q (e i)).gens (q (e i)).top (q (e i)).u (q (e i)).faithful
        (hs (e i)) C hC (hmL (e i)) (hfail (e i))) hr'
    have hDc := treeLeafDeckDisplay h' hb' C hC
      (fun i => failLevel (A (e i)) (q (e i)).gens (q (e i)).top (q (e i)).u (q (e i)).faithful
        (hs (e i)) C hC (hmL (e i)) (hfail (e i))) hr'
    have hBc := listedPullbackDemand h' hDc
      (fun i => (treeState (A (e i)) (q (e i)).gens (q (e i)).top (q (e i)).u (q (e i)).faithful
        C hC _).K_le_leafStab)
    have hProj := deckProjMap hDc hDp
    conv => arg 6; ext i; dsimp only [buildFailedLarge]; rw [dite_eq_left i.property]
    exact TreeDispatched.failedLarge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hDp hBc hProj
  · let e := @Subtype.val α (fun i => ¬ P i)
    have h' := h.reindex e
    have hb' := hb.reindex e
    have hr' := hr.reindex e
    have hDp := treeDeckDisplay h' hb' C hC
      (fun i => failLevel (A (e i)) (q (e i)).gens (q (e i)).top (q (e i)).u (q (e i)).faithful
        (hs (e i)) C hC (hmL (e i)) (hfail (e i))) hr'
    have hDc := treeDeckDisplay h' hb' C hC
      (fun i => failLevel (A (e i)) (q (e i)).gens (q (e i)).top (q (e i)).u (q (e i)).faithful
        (hs (e i)) C hC (hmL (e i)) (hfail (e i)) + 1) (hr'.add (Num.const _ 1))
    have hlt : ∀ i, failLevel (A (e i)) (q (e i)).gens (q (e i)).top (q (e i)).u (q (e i)).faithful
        (hs (e i)) C hC (hmL (e i)) (hfail (e i)) <
        (treeDepth (A (e i)) (q (e i)).gens (q (e i)).top (q (e i)).u (q (e i)).faithful
          C hC (hs (e i))).val := fun i =>
      lt_of_le_of_ne (failLevel_bounds _ _ _ _ _ _ _ _ (hmL (e i)) (hfail (e i))).2 i.property
    have hpass1 : ∀ i, levelPasses (A (e i)) (q (e i)).gens (q (e i)).top (q (e i)).u
        (q (e i)).faithful C hC
        (failLevel (A (e i)) (q (e i)).gens (q (e i)).top (q (e i)).u (q (e i)).faithful
          (hs (e i)) C hC (hmL (e i)) (hfail (e i)) + 1) :=
      fun i => failLevel_succ_passes _ _ _ _ _ _ _ _ (hmL (e i)) (hfail (e i)) (hlt i)
    have hBc := listedLiftDemandDet h' hDc
      (fun i => (treeState (A (e i)) (q (e i)).gens (q (e i)).top (q (e i)).u (q (e i)).faithful
        C hC _).hH_le) hpass1
    have hProj := deckProjMap hDc hDp
    conv => arg 6; ext i; dsimp only [buildFailedLarge]; rw [dite_eq_right i.property]
    exact TreeDispatched.failedLarge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hDp hBc hProj

/-- Physical dispatch of `buildSmallRoot`. -/
theorem buildSmallRoot_dispatched (h : Listed Γ q d A)
    (hlin : ∀ i, (A i).Linear)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (hs : ∀ i, 1 ≤ Fintype.card (X i)) (C : ℕ) (hC : 8 ≤ C)
    (hsmall : ∀ i, (centerStab (A i)).index < 2 ^ (C * Fintype.card (X i)))
    (hpass_below : ∀ i, 1 ≤ (treeDepth (A i) (q i).gens (q i).top (q i).u (q i).faithful
      C hC (hs i)).val →
      levelPasses (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC 1) :
    TreeDispatched Γ q d A C
      (fun i => buildSmallRoot (A i) ((q i).localBasis d) (q i).gens (q i).top
        (q i).u (q i).faithful (hs i) C hC (hlin i) (hsmall i) (hpass_below i)) := by
  have hdepth := treeDepthNum h hb hs C hC
  let P : α → Prop := fun i =>
    (treeDepth (A i) (q i).gens (q i).top (q i).u (q i).faithful C hC (hs i)).val = 0
  apply TreeDispatched.branch P (bit_isZero hdepth)
  · let e := @Subtype.val α P
    have h' := h.reindex e
    have hb' := hb.reindex e
    have hDr := treeDeckDisplay h' hb' C hC (fun _ => 0) (Num.const _ 0)
    have hDc := treeLeafDeckDisplay h' hb' C hC (fun _ => 0) (Num.const _ 0)
    have hBc := listedPullbackDemand h' hDc
      (fun i => (treeState (A (e i)) (q (e i)).gens (q (e i)).top (q (e i)).u (q (e i)).faithful
        C hC 0).K_le_leafStab)
    have hProj := deckProjMap hDc hDr
    conv => arg 6; ext i; dsimp only [buildSmallRoot]; rw [dite_eq_left i.property]
    exact TreeDispatched.smallRoot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hDr hBc hProj
  · let e := @Subtype.val α (fun i => ¬ P i)
    have h' := h.reindex e
    have hb' := hb.reindex e
    have hDr := treeDeckDisplay h' hb' C hC (fun _ => 0) (Num.const _ 0)
    have hDc := treeDeckDisplay h' hb' C hC (fun _ => 1) (Num.const _ 1)
    have hpass1 : ∀ i, levelPasses (A (e i)) (q (e i)).gens (q (e i)).top (q (e i)).u
        (q (e i)).faithful C hC 1 :=
      fun i => hpass_below (e i) (Nat.pos_of_ne_zero i.property)
    have hBc := listedLiftDemandDet h' hDc
      (fun i => (treeState (A (e i)) (q (e i)).gens (q (e i)).top (q (e i)).u (q (e i)).faithful
        C hC 1).hH_le) hpass1
    have hProj := deckProjMap hDc hDr
    conv => arg 6; ext i; dsimp only [buildSmallRoot]; rw [dite_eq_right i.property]
    exact TreeDispatched.smallRoot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hDr hBc hProj

private theorem bit_lt_num {a b : α → ℕ} (ha : Num Γ a) (hb : Num Γ b) :
    Num Γ (fun i => bit (a i < b i)) := by
  apply (ha.iteLt hb (Num.const Γ 1) (Num.const Γ 0)).congr
  intro i
  by_cases h : a i < b i <;> simp [bit, h]

/-- Complete physical RAM replay of `syncScan` from `Listed Γ q d A`, `A.Linear`,
`2 ^ |X|`, and `1 ≤ |X|`. -/
theorem syncScan_dispatched (h : Listed Γ q d A)
    (hlin : ∀ i, (A i).Linear)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (hs : ∀ i, 1 ≤ Fintype.card (X i))
    (C : ℕ) (hC : 8 ≤ C) :
    TreeDispatched Γ q d A C
      (fun i => syncScan (A i) ((q i).localBasis d) (q i).gens (q i).top
        (q i).u (q i).faithful (hs i) C hC (hlin i)) := by
  let Psmall : α → Prop := fun i => (centerStab (A i)).index < 2 ^ (C * Fintype.card (X i))
  apply TreeDispatched.branch Psmall (bit_lt_num (rootCentersNum h) (expBudgetNum hb C))
  · let e₁ := @Subtype.val α Psmall
    have h₁ := h.reindex e₁
    have hb₁ := hb.reindex e₁
    have hdepth₁ := treeDepthNum h₁ hb₁ (fun i => hs (e₁ i)) C hC
    let Pzero : Subtype Psmall → Prop := fun i =>
      (treeDepth (A (e₁ i)) (q (e₁ i)).gens (q (e₁ i)).top (q (e₁ i)).u (q (e₁ i)).faithful
        C hC (hs (e₁ i))).val = 0
    apply TreeDispatched.branch Pzero (bit_isZero hdepth₁)
    · let e₂ := @Subtype.val _ Pzero
      have hsr := buildSmallRoot_dispatched (h₁.reindex e₂) (fun i => hlin (e₁ (e₂ i)))
        (hb₁.reindex e₂) (fun i => hs (e₁ (e₂ i))) C hC
        (fun i => (e₂ i).property) (fun i h1 => by
          have h0 : (treeDepth (A (e₁ (e₂ i))) (q (e₁ (e₂ i))).gens (q (e₁ (e₂ i))).top
            (q (e₁ (e₂ i))).u (q (e₁ (e₂ i))).faithful C hC (hs (e₁ (e₂ i)))).val = 0 := i.property
          omega)
      refine hsr.congr fun i => ?_
      dsimp only [syncScan]
      rw [dite_eq_left (e₂ i).property, dite_eq_left i.property]
    · let e₂ := @Subtype.val _ (fun i => ¬ Pzero i)
      have h₂ := h₁.reindex e₂
      have hb₂ := hb₁.reindex e₂
      let Ppass1 : Subtype (fun i => ¬ Pzero i) → Prop := fun i =>
        levelPasses (A (e₁ (e₂ i))) (q (e₁ (e₂ i))).gens (q (e₁ (e₂ i))).top
          (q (e₁ (e₂ i))).u (q (e₁ (e₂ i))).faithful C hC 1
      apply TreeDispatched.branch Ppass1 (levelPassesBit h₂ hb₂ C hC (fun _ => 1) (Num.const _ 1))
      · let e₃ := @Subtype.val _ Ppass1
        have hsr := buildSmallRoot_dispatched (h₂.reindex e₃) (fun i => hlin (e₁ (e₂ (e₃ i))))
          (hb₂.reindex e₃) (fun i => hs (e₁ (e₂ (e₃ i)))) C hC
          (fun i => (e₂ (e₃ i)).property) (fun i _ => i.property)
        refine hsr.congr fun i => ?_
        dsimp only [syncScan]
        rw [dite_eq_left (e₂ (e₃ i)).property, dite_eq_right (e₃ i).property, dite_eq_left i.property]
      · let e₃ := @Subtype.val _ (fun i => ¬ Ppass1 i)
        have hmL : ∀ i, minLarge (A (e₁ (e₂ (e₃ i)))) (Fintype.card (X (e₁ (e₂ (e₃ i))))) C ≤
            (treeDepth (A (e₁ (e₂ (e₃ i)))) (q (e₁ (e₂ (e₃ i)))).gens (q (e₁ (e₂ (e₃ i)))).top
              (q (e₁ (e₂ (e₃ i)))).u (q (e₁ (e₂ (e₃ i)))).faithful
              C hC (hs (e₁ (e₂ (e₃ i))))).val := fun i => by
          have hsm : (centerStab (A (e₁ (e₂ (e₃ i))))).index <
              2 ^ (C * Fintype.card (X (e₁ (e₂ (e₃ i))))) := (e₂ (e₃ i)).property
          have hnz : (treeDepth (A (e₁ (e₂ (e₃ i)))) (q (e₁ (e₂ (e₃ i)))).gens
              (q (e₁ (e₂ (e₃ i)))).top (q (e₁ (e₂ (e₃ i)))).u (q (e₁ (e₂ (e₃ i)))).faithful
              C hC (hs (e₁ (e₂ (e₃ i))))).val ≠ 0 := (e₃ i).property
          simp [minLarge, hsm]
          omega
        have hfail : ∀ i, ¬ levelPasses (A (e₁ (e₂ (e₃ i)))) (q (e₁ (e₂ (e₃ i)))).gens
            (q (e₁ (e₂ (e₃ i)))).top (q (e₁ (e₂ (e₃ i)))).u (q (e₁ (e₂ (e₃ i)))).faithful C hC
            (minLarge (A (e₁ (e₂ (e₃ i)))) (Fintype.card (X (e₁ (e₂ (e₃ i))))) C) := fun i => by
          have hsm : (centerStab (A (e₁ (e₂ (e₃ i))))).index <
              2 ^ (C * Fintype.card (X (e₁ (e₂ (e₃ i))))) := (e₂ (e₃ i)).property
          simpa [minLarge, hsm] using i.property
        have hfl := buildFailedLarge_dispatched (h₂.reindex e₃) (fun i => hlin (e₁ (e₂ (e₃ i))))
          (hb₂.reindex e₃) (fun i => hs (e₁ (e₂ (e₃ i)))) C hC hmL hfail
        refine hfl.congr fun i => ?_
        dsimp only [syncScan]
        rw [dite_eq_left (e₂ (e₃ i)).property, dite_eq_right (e₃ i).property,
          dite_eq_right i.property]
  · let e₁ := @Subtype.val α (fun i => ¬ Psmall i)
    have h₁ := h.reindex e₁
    have hb₁ := hb.reindex e₁
    let Ppass0 : Subtype (fun i => ¬ Psmall i) → Prop := fun i =>
      levelPasses (A (e₁ i)) (q (e₁ i)).gens (q (e₁ i)).top
        (q (e₁ i)).u (q (e₁ i)).faithful C hC 0
    apply TreeDispatched.branch Ppass0 (levelPassesBit h₁ hb₁ C hC (fun _ => 0) (Num.const _ 0))
    · let e₂ := @Subtype.val _ Ppass0
      have h₂ := h₁.reindex e₂
      have hb₂ := hb₁.reindex e₂
      have hDr := treeDeckDisplay h₂ hb₂ C hC (fun _ => 0) (Num.const _ 0)
      have hBr := listedLiftDemandDet h₂ hDr
        (fun i => (treeState (A (e₁ (e₂ i))) (q (e₁ (e₂ i))).gens (q (e₁ (e₂ i))).top
          (q (e₁ (e₂ i))).u (q (e₁ (e₂ i))).faithful C hC 0).hH_le)
        (fun i => i.property)
      conv => arg 6; ext i; dsimp only [syncScan]; rw [dite_eq_right (e₂ i).property, dite_eq_left i.property]
      exact TreeDispatched.rootSuccess _ _ _ _ _ hBr
    · let e₂ := @Subtype.val _ (fun i => ¬ Ppass0 i)
      have hmL : ∀ i, minLarge (A (e₁ (e₂ i))) (Fintype.card (X (e₁ (e₂ i)))) C ≤
          (treeDepth (A (e₁ (e₂ i))) (q (e₁ (e₂ i))).gens (q (e₁ (e₂ i))).top
            (q (e₁ (e₂ i))).u (q (e₁ (e₂ i))).faithful C hC (hs (e₁ (e₂ i)))).val := fun i => by
        have hns : ¬ (centerStab (A (e₁ (e₂ i)))).index <
            2 ^ (C * Fintype.card (X (e₁ (e₂ i)))) := (e₂ i).property
        simp [minLarge, hns]
      have hfail : ∀ i, ¬ levelPasses (A (e₁ (e₂ i))) (q (e₁ (e₂ i))).gens
          (q (e₁ (e₂ i))).top (q (e₁ (e₂ i))).u (q (e₁ (e₂ i))).faithful C hC
          (minLarge (A (e₁ (e₂ i))) (Fintype.card (X (e₁ (e₂ i)))) C) := fun i => by
        have hns : ¬ (centerStab (A (e₁ (e₂ i)))).index <
            2 ^ (C * Fintype.card (X (e₁ (e₂ i)))) := (e₂ i).property
        simpa [minLarge, hns] using i.property
      have hfl := buildFailedLarge_dispatched (h₁.reindex e₂) (fun i => hlin (e₁ (e₂ i)))
        (hb₁.reindex e₂) (fun i => hs (e₁ (e₂ i))) C hC hmL hfail
      refine hfl.congr fun i => ?_
      dsimp only [syncScan]
      rw [dite_eq_right (e₂ i).property, dite_eq_right i.property]

/-- Derive `1 ≤ Fintype.card X` automatically when `Common.Successful` fails on `A`. -/
theorem one_le_degree_of_not_successful {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W] {d : Hand}
    (q : Comparison p G X W) (A : Demand q.P q.R q.x.val q.y.val d)
    (hf : ¬ Common.Successful A.rules q.gens) : 1 ≤ Fintype.card X := by
  have hf' : ¬ ((∃ p, Common.Target A.rules 1 p) ∧
      ∀ g ∈ q.gens, ∃ p, Common.Source A.rules g p) := by
    rintro ⟨ht, hs⟩
    exact hf ⟨ht, fun j => hs _ (List.get_mem _ j)⟩
  have hni := not_injective_of_not_successful A.rules hf'
  have h2 := demand_two_le_degree A q.π q.inj hni
  omega

/-- Convenience entry point deriving `1 ≤ |X|` directly from `¬ Common.Successful`. -/
theorem syncScan_of_not_successful (h : Listed Γ q d A)
    (hlin : ∀ i, (A i).Linear)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (hf : ∀ i, ¬ Common.Successful (A i).rules (q i).gens)
    (C : ℕ) (hC : 8 ≤ C) :
    TreeDispatched Γ q d A C
      (fun i => syncScan (A i) ((q i).localBasis d) (q i).gens (q i).top
        (q i).u (q i).faithful (one_le_degree_of_not_successful (q i) (A i) (hf i)) C hC (hlin i)) :=
  syncScan_dispatched h hlin hb (fun i => one_le_degree_of_not_successful (q i) (A i) (hf i)) C hC

end ScanRAM

end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree
