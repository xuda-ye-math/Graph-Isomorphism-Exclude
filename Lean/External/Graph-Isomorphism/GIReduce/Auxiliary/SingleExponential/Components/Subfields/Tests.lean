module

public import GIReduce.Auxiliary.SingleExponential.Components.Common.Finish
public import GIReduce.Auxiliary.SingleExponential.Components.Subfields.Center
public import GITheory.Auxiliary.SingleExponential.Components.Subfields.Pairs

@[expose] public section

/-!
# Algorithmic ordered-pair unit tests and canonical witness slots

In corner coordinates, testing whether two same-center leaves admit a
common source or target unit reduces to `Common.find` between the
intersected kernel and the intersected translated space. Scanning the
ordered product `Fin (A.n * A.n)` identifies either the first failing
same-center pair or, when all pair tests pass while common tests fail,
the first same-center pair with unequal kernels.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Subfields

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Ideals Aggregate Module MulOpposite

section UnitFind

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}
    (A : Demand P R x y d)
    (b : ∀ c : (vertex P R d).Center, IndexedBasis (ZMod p) (Corner c))

/-- Deterministic search for a simultaneous source unit for pair `p` at label `g`. -/
def pairSourceFind (q : SameCenter A.c) (g : G) : Option (Corner (pairCenter q))ˣ :=
  Common.find (b (pairCenter q)).2 (pairK A.rules q).toSubmodule (pairSourceSpace A.rules q g)

/-- Deterministic search for a simultaneous target unit for pair `p` at label `g`. -/
def pairTargetFind (q : SameCenter A.c) (g : G) : Option (Corner (pairCenter q))ˣ :=
  Common.find (b (pairCenter q)).2 (pairK A.rules q).toSubmodule (pairTargetSpace A.rules q g)

private theorem post_eq_mulRight {C : Type} [Ring C] [Algebra (ZMod p) C] (a : C) :
    Common.post p C (op a) = LinearMap.mulRight (ZMod p) a := by
  ext z
  rfl

theorem pairSourceFind_some {q : SameCenter A.c} {g : G} {u : (Corner (pairCenter q))ˣ}
    (h : pairSourceFind A b q g = some u) : u ∈ pairSource A.rules q g := by
  have hmap := Common.find_some (b (pairCenter q)).2 _ _ h
  apply (mem_pairSource_iff A.rules q g u).mpr
  rw [← hmap]
  exact ⟨1, (pairK A.rules q).one_mem, one_mul u.val⟩

theorem pairSourceFind_isSome (q : SameCenter A.c) (g : G) :
    (pairSourceFind A b q g).isSome ↔ (pairSource A.rules q g).Nonempty := by
  rw [pairSourceFind, Common.find_iff, pairSource_nonempty_iff_map]
  exact exists_congr fun u => by rw [post_eq_mulRight]

theorem pairTargetFind_some {q : SameCenter A.c} {g : G} {u : (Corner (pairCenter q))ˣ}
    (h : pairTargetFind A b q g = some u) : u ∈ pairTarget A.rules q g := by
  have hmap := Common.find_some (b (pairCenter q)).2 _ _ h
  apply (mem_pairTarget_iff A.rules q g u).mpr
  rw [← hmap]
  exact ⟨1, (pairK A.rules q).one_mem, one_mul u.val⟩

theorem pairTargetFind_isSome (q : SameCenter A.c) (g : G) :
    (pairTargetFind A b q g).isSome ↔ (pairTarget A.rules q g).Nonempty := by
  rw [pairTargetFind, Common.find_iff, pairTarget_nonempty_iff_map]
  exact exists_congr fun u => by rw [post_eq_mulRight]

end UnitFind

section Slots

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}
    (A : Demand P R x y d) (l : List G)

/-- Slot `r : Fin (A.n * A.n)` encodes a pair of leaves sharing the same center. -/
def SameSlot (r : Fin (A.n * A.n)) : Prop :=
  A.c r.divNat = A.c r.modNat

/-- Slot `r` passes all ordered-pair tests (vacuously when the two leaves have different centers). -/
def PairPasses (r : Fin (A.n * A.n)) : Prop :=
  ∀ h : SameSlot A r,
    (pairTarget A.rules ⟨(r.divNat, r.modNat), h⟩ 1).Nonempty ∧
      ∀ j : Fin l.length, (pairSource A.rules ⟨(r.divNat, r.modNat), h⟩ (l.get j)).Nonempty

/-- Every same-center pair passes the identity target test and all generator source tests. -/
def AllPairsPass : Prop :=
  ∀ r : Fin (A.n * A.n), PairPasses A l r

/-- Slot `r` has equal leaf kernels whenever its two leaves share the same center. -/
def PairEqualK (r : Fin (A.n * A.n)) : Prop :=
  ∀ h : SameSlot A r, A.rules.K r.divNat = castSubalgebra h.symm (A.rules.K r.modNat)

private theorem exists_slot (z w : A.Index) :
    ∃ r : Fin (A.n * A.n), r.divNat = z ∧ r.modNat = w := by
  refine ⟨finProdFinEquiv (z, w), ?_, ?_⟩
  · have h := finProdFinEquiv.symm_apply_apply (z, w)
    exact congrArg Prod.fst h
  · have h := finProdFinEquiv.symm_apply_apply (z, w)
    exact congrArg Prod.snd h

theorem allPairsPass_iff :
    AllPairsPass A l ↔
      (∀ q : SameCenter A.c, (pairTarget A.rules q 1).Nonempty) ∧
      (∀ g ∈ l, ∀ q : SameCenter A.c, (pairSource A.rules q g).Nonempty) := by
  constructor
  · intro hall
    refine ⟨fun q => ?_, fun g hg q => ?_⟩
    · obtain ⟨r, h1, h2⟩ := exists_slot A q.1.1 q.1.2
      have hsame : SameSlot A r := by rw [SameSlot, h1, h2]; exact q.2
      have hpair : (⟨(r.divNat, r.modNat), hsame⟩ : SameCenter A.c) = q :=
        Subtype.ext (Prod.ext h1 h2)
      have ht := (hall r hsame).1
      exact (show ∀ q₁ q₂ : SameCenter A.c, q₁ = q₂ →
        (pairTarget A.rules q₁ 1).Nonempty → (pairTarget A.rules q₂ 1).Nonempty from
          by rintro q₁ _ rfl h; exact h) _ q hpair ht
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hg
      obtain ⟨r, h1, h2⟩ := exists_slot A q.1.1 q.1.2
      have hsame : SameSlot A r := by rw [SameSlot, h1, h2]; exact q.2
      have hpair : (⟨(r.divNat, r.modNat), hsame⟩ : SameCenter A.c) = q :=
        Subtype.ext (Prod.ext h1 h2)
      have hs := (hall r hsame).2 j
      exact (show ∀ q₁ q₂ : SameCenter A.c, q₁ = q₂ →
        (pairSource A.rules q₁ (l.get j)).Nonempty →
        (pairSource A.rules q₂ (l.get j)).Nonempty from
          by rintro q₁ _ rfl h; exact h) _ q hpair hs
  · rintro ⟨ht, hs⟩ r hsame
    exact ⟨ht _, fun j => hs _ (List.get_mem l j) _⟩

theorem allPairsPass_target (hall : AllPairsPass A l) (q : SameCenter A.c) :
    (pairTarget A.rules q 1).Nonempty :=
  ((allPairsPass_iff A l).mp hall).1 q

theorem allPairsPass_source (hall : AllPairsPass A l) (hl : listGroup l = ⊤)
    (g : G) (q : SameCenter A.c) : (pairSource A.rules q g).Nonempty :=
  pairSource_all_of_gens A.rules l hl ((allPairsPass_iff A l).mp hall).2 g q

open Classical in
theorem exists_failing_nat (hf : ¬ AllPairsPass A l) :
    ∃ k : ℕ, ∃ hk : k < A.n * A.n, ¬ PairPasses A l ⟨k, hk⟩ := by
  by_contra h
  push Not at h
  exact hf fun r => h r.val r.isLt

/-- First slot in `Fin (A.n * A.n)` that fails an ordered-pair test. -/
def failingSlot (hf : ¬ AllPairsPass A l) : Fin (A.n * A.n) := by
  classical
  exact ⟨Nat.find (exists_failing_nat A l hf), (Nat.find_spec (exists_failing_nat A l hf)).1⟩

theorem failingSlot_spec (hf : ¬ AllPairsPass A l) :
    ¬ PairPasses A l (failingSlot A l hf) := by
  classical
  exact (Nat.find_spec (exists_failing_nat A l hf)).2

theorem failingSlot_before (hf : ¬ AllPairsPass A l) (j : Fin (A.n * A.n))
    (hj : j.val < (failingSlot A l hf).val) : PairPasses A l j := by
  classical
  by_contra h
  exact Nat.find_min (exists_failing_nat A l hf) hj ⟨j.isLt, h⟩

theorem failingSlot_same (hf : ¬ AllPairsPass A l) :
    SameSlot A (failingSlot A l hf) := by
  by_contra h
  exact failingSlot_spec A l hf fun hs => (h hs).elim

/-- The canonical failing same-center pair extracted from `failingSlot`. -/
def failingPair (hf : ¬ AllPairsPass A l) : SameCenter A.c :=
  ⟨((failingSlot A l hf).divNat, (failingSlot A l hf).modNat), failingSlot_same A l hf⟩

theorem failingPair_fails (hf : ¬ AllPairsPass A l) :
    ¬ (pairTarget A.rules (failingPair A l hf) 1).Nonempty ∨
      ∃ g ∈ l, ¬ (pairSource A.rules (failingPair A l hf) g).Nonempty := by
  have hspec := failingSlot_spec A l hf
  by_contra h
  push Not at h
  apply hspec
  intro hs
  exact ⟨h.1, fun j => h.2 (l.get j) (List.get_mem l j)⟩

private theorem common_successful_iff_mem :
    Common.Successful A.rules l ↔
      (∃ u, Common.Target A.rules 1 u) ∧ ∀ g ∈ l, ∃ u, Common.Source A.rules g u := by
  unfold Common.Successful
  refine and_congr_right fun _ => ?_
  constructor
  · intro h g hg
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hg
    exact h j
  · intro h j
    exact h _ (List.get_mem l j)

theorem exists_not_pairEqualK (hall : AllPairsPass A l)
    (hfail : ¬ Common.Successful A.rules l) :
    ∃ r : Fin (A.n * A.n), ¬ PairEqualK A r := by
  have hfail' : ¬ ((∃ u, Common.Target A.rules 1 u) ∧ ∀ g ∈ l, ∃ u, Common.Source A.rules g u) :=
    fun h => hfail ((common_successful_iff_mem A l).mpr h)
  obtain ⟨q, hq⟩ := exists_ne_K_of_all_pairs_and_not_successful A.rules l
    ((allPairsPass_iff A l).mp hall).1 ((allPairsPass_iff A l).mp hall).2 hfail'
  obtain ⟨r, h1, h2⟩ := exists_slot A q.1.1 q.1.2
  have hsame : SameSlot A r := by rw [SameSlot, h1, h2]; exact q.2
  refine ⟨r, fun heq => hq ?_⟩
  have hpair : (⟨(r.divNat, r.modNat), hsame⟩ : SameCenter A.c) = q :=
    Subtype.ext (Prod.ext h1 h2)
  have h0 := heq hsame
  have ht : ∀ (q₁ q₂ : SameCenter A.c) (e : q₁ = q₂),
      A.rules.K q₁.1.1 = castSubalgebra q₁.2.symm (A.rules.K q₁.1.2) →
      A.rules.K q₂.1.1 = castSubalgebra q₂.2.symm (A.rules.K q₂.1.2) := by
    rintro q₁ _ rfl h
    exact h
  exact ht ⟨(r.divNat, r.modNat), hsame⟩ q hpair h0

open Classical in
theorem exists_unequal_nat (hall : AllPairsPass A l)
    (hfail : ¬ Common.Successful A.rules l) :
    ∃ k : ℕ, ∃ hk : k < A.n * A.n, ¬ PairEqualK A ⟨k, hk⟩ := by
  obtain ⟨r, hr⟩ := exists_not_pairEqualK A l hall hfail
  exact ⟨r.val, r.isLt, hr⟩

/-- First slot in `Fin (A.n * A.n)` encoding a same-center pair with unequal kernels. -/
def unequalSlot (hall : AllPairsPass A l) (hfail : ¬ Common.Successful A.rules l) :
    Fin (A.n * A.n) := by
  classical
  exact ⟨Nat.find (exists_unequal_nat A l hall hfail),
    (Nat.find_spec (exists_unequal_nat A l hall hfail)).1⟩

theorem unequalSlot_spec (hall : AllPairsPass A l) (hfail : ¬ Common.Successful A.rules l) :
    ¬ PairEqualK A (unequalSlot A l hall hfail) := by
  classical
  exact (Nat.find_spec (exists_unequal_nat A l hall hfail)).2

theorem unequalSlot_before (hall : AllPairsPass A l) (hfail : ¬ Common.Successful A.rules l)
    (j : Fin (A.n * A.n)) (hj : j.val < (unequalSlot A l hall hfail).val) :
    PairEqualK A j := by
  classical
  by_contra h
  exact Nat.find_min (exists_unequal_nat A l hall hfail) hj ⟨j.isLt, h⟩

theorem unequalSlot_same (hall : AllPairsPass A l) (hfail : ¬ Common.Successful A.rules l) :
    SameSlot A (unequalSlot A l hall hfail) := by
  by_contra h
  exact unequalSlot_spec A l hall hfail fun hs => (h hs).elim

/-- The canonical same-center pair with unequal kernels extracted from `unequalSlot`. -/
def unequalPair (hall : AllPairsPass A l) (hfail : ¬ Common.Successful A.rules l) :
    SameCenter A.c :=
  ⟨((unequalSlot A l hall hfail).divNat, (unequalSlot A l hall hfail).modNat),
    unequalSlot_same A l hall hfail⟩

theorem unequalPair_ne (hall : AllPairsPass A l) (hfail : ¬ Common.Successful A.rules l) :
    A.rules.K (unequalPair A l hall hfail).1.1 ≠
      castSubalgebra (unequalPair A l hall hfail).2.symm
        (A.rules.K (unequalPair A l hall hfail).1.2) :=
  fun heq => unequalSlot_spec A l hall hfail fun _ => heq

end Slots

end GI.Auxiliary.SingleExponential.Components.Subfields
