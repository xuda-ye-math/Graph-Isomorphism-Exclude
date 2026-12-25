module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Data
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Tree.Relaxed
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Relax
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Price

@[expose] public section

/-!
# Failure with the actual relaxation tested at a large level

A failure for the original leaves alone would not justify the table of
relaxed comparisons. The scan stores the relaxation and its failing test
together with the original leaves that describe its cells.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Position.Batches Ideals Aggregate

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}
    {A : Demand P R x y d} {l : List G} {s C : ℕ}

theorem Below.success_relaxes {D : Deck G} (B : Below A D) (hJ : D.J ≤ centerStab A)
    (v : Relaxation B.child s) (h : (B.level hJ).Successful B.child.rules l) :
    (B.level hJ).Successful v.result.rules l where
  source i g hg := by
    obtain ⟨u, hu⟩ := h.source i g hg
    exact ⟨u, fun z hz => v.source z _ (hu z hz)⟩
  target i := by
    obtain ⟨u, hu⟩ := h.target i
    exact ⟨u, fun z hz => v.target z _ (hu z hz)⟩

structure ThinFailure (A : Demand P R x y d) (l : List G) (s C : ℕ) where
  F : FailedLarge A l s C
  v : Relaxation F.child s
  fail : ¬ F.level.Successful v.result.rules l

namespace ThinFailure

def ofBelow {D : Deck G} (h0 : UnitBase D) (hJ : D.J ≤ centerStab A) (B : Below A D)
    (v : Relaxation B.child s) (width : B.k ≤ max 1 (s ^ 2) * 2 ^ (8 * s))
    (big : 2 ^ (C * s) ≤ D.size) (pow7 : D.size ^ 7 ≤ A.n ^ 8)
    (fail : ¬ (B.level hJ).Successful v.result.rules l) : ThinFailure A l s C where
  F := ⟨D, h0, hJ, B.child, B.lin, B.size, B.proj, B.proj_eq, B.proj_center, B.level hJ,
    fun _ _ => Iff.rfl, B.k, B.card, width, big, pow7, mt (B.success_relaxes hJ v) fail⟩
  v := v
  fail := fail

/-- The label table uses the failing relaxed rules and the original movement. -/
def tested (B : ThinFailure A l s C) : FailedLarge A l s C :=
  { B.F with child := B.v.result, lin := B.v.linear B.F.lin, failed := B.fail }

theorem count (B : ThinFailure A l s largeLevelC) (hs : 1 ≤ s) {c m : ℕ}
    (hc : 32 ≤ c) (hm : m ≤ 2 ^ (2 * s)) :
    m * (B.F.deck.size * B.F.deck.size) ≤ eighthRoot B.F.deck.size ^ c :=
  (Nat.mul_le_mul_right _ hm).trans (large_level_field_count hs B.F.big hc)

end ThinFailure

end GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
