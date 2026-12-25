module

public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Sum

@[expose] public section

/-!
# Displayed annihilators and their dimension colors

Multiplication on the selected side is evaluated only at the
corner basis. Kernel rows are reduced in the same coordinates, so
their count is the color seen by the comparison table.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Covering

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, Finite (W i)]
variable [∀ i, DecidableEq (W i)]
variable {o : ∀ i, (q i).Orbit}

open GI.Auxiliary.Common GI.Position

namespace Comparison

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [Fintype X] [DecidableEq X]
    [Ring W] [Algebra (ZMod p) W] (q : Comparison p G X W) (d : Hand)

abbrev side := vertex q.P q.R d

def sideBasis : IndexedBasis (ZMod p) (q.side d).coeff := by
  cases d
  · exact q.aBasis
  · exact q.bBasis

abbrev localBasis (z : (q.side d).Center) := cornerBasis (q.sideBasis d).2 z

end Comparison

namespace View

variable (v : View Γ q) (d : Hand)

omit [∀ i, Finite (W i)] [∀ i, DecidableEq (W i)] in
include v in
theorem side : BasisRAM.Map Γ (fun i => ((q i).sideBasis d).2) (fun i => (q i).ambient.2)
    (fun i => ((q i).side d).coeff.val.toLinearMap) := by
  cases d
  · exact v.first
  · exact v.second

omit [∀ i, Finite (W i)] [∀ i, DecidableEq (W i)] in
include v in
theorem localCorner (z : ∀ i, ((q i).side d).Center)
    (hz : Word Γ (fun i => vector (q i).ambient.2 (z i).val.val)) :
    DisplayedCorner Γ (fun i => ((q i).sideBasis d).2) z :=
  displayCorner (restricted v.algebra (fun i => ((q i).side d).coeff.val)
    (fun _ => Subtype.val_injective) (v.side d)) _
      ((v.side d).back (fun _ => Subtype.val_injective) _ hz)

end View

variable [∀ i, DecidableEq (G i)]

namespace Chart

variable (h : Chart Γ q o) (v : Presented Γ q)
    {D : ∀ i, Deck (G i)}
    (u : CoverRAM.Display Γ (fun i => (q i).u) D)
    (a : ∀ i, (o i).Index) (ha : Num Γ (fun i => (a i).val))
    (j : ∀ i, (D i).Index) (hj : Num Γ (fun i => (j i).val))

include h v

variable (d : Hand) (x : ∀ i, W i) (hx : Word Γ (fun i => vector (q i).ambient.2 (x i)))

include u ha hj hx

theorem test :
    BasisRAM.Map Γ (fun i => ((q i).localBasis d
      (Aggregate.center d (o i) (a i) (D i) (j i))).2) (fun i => (q i).ambient.2)
      (fun i => Aggregate.test (q i).P (q i).R d (Aggregate.center d (o i) (a i) (D i) (j i))
        (batch (o i) (a i) (D i) (j i)) (x i)) := by
  let n := fun i => ((q i).localBasis d (Aggregate.center d (o i) (a i) (D i) (j i))).1
  have e := (v.toView.localCorner d _ (h.center v u a ha j hj d)).inclusion.thenMap
    (v.toView.side d)
  refine ⟨e.source,e.target,e.source.collect _ _ ?_⟩
  have r := (e.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n)
  have s := (h.sum v u a ha j hj x hx).liftFin n
  cases d
  · exact (v.algebra.liftFin n).mul _ _ s r
  · exact (v.algebra.liftFin n).mul _ _ r s

theorem annihilator :
    Subbasis Γ (fun i => ((q i).localBasis d (Aggregate.center d (o i) (a i) (D i) (j i))).2)
      (fun i => ideal d (o i) (a i) (D i) (x i) (j i)) := by
  have e := h.test v u a ha j hj d x hx
  refine reduced e.source _ _ ?_ (e.fiber (fun _ => []) (Elimination.empty _))
  intro i
  rw [Fiber.span,show rowSpan (ZMod (p i)) ([] : List (W i)) = ⊥ by simp [rowSpan]]
  rfl

theorem color : Num Γ (fun i => finrank (ZMod (p i))
    (ideal d (o i) (a i) (D i) (x i) (j i))) := by
  apply (h.annihilator v u a ha j hj d x hx).source.size.congr
  intro i
  exact ((finrank_eq_card_basis (standardBasis
    ((q i).localBasis d (Aggregate.center d (o i) (a i) (D i) (j i))).2
    (ideal d (o i) (a i) (D i) (x i) (j i))).2).trans (Fintype.card_fin _)).symm

end Chart
end GI.RAM.Auxiliary.SingleExponential.Components
