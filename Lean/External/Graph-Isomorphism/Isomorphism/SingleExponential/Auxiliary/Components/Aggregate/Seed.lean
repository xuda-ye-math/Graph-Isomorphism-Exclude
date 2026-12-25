module

public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Direct
public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Batched
public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Colors
public import Isomorphism.SingleExponential.Auxiliary.Components.Full

@[expose] public section

/-!
# Choosing a proper endpoint and testing its charge

Start at the first failed pair of endpoint projections. The orbit
scan also gives its row number. Test the first projection again at
that pair to choose which of the two endpoints to restrict.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate

namespace Comparison

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W]
    [Finite W] [DecidableEq W] (q : Comparison p G X W)

def seedIndex (z : q.Address) : (q.ordered z).Index :=
  ⟨_,List.idxOf_lt_length_of_mem (q.seed z)⟩

theorem atSeed (z : q.Address) : (q.ordered z).addr (q.seedIndex z) = z :=
  List.idxOf_get (List.idxOf_lt_length_of_mem (q.seed z))

variable (f : ¬q.full)

abbrev focus := q.ordered (q.loss f)
abbrev focusIndex := q.seedIndex (q.loss f)
abbrev chooseRight := q.leftK (q.loss f) = ⊤

theorem properLeft (e : ¬q.chooseRight f) :
    Aggregate.loss .left (q.focus f) (q.focusIndex f) q.x.val := by
  change Endpoints.left q.P q.R q.x.val ((q.ordered (q.loss f)).addr (q.seedIndex (q.loss f))) ≠ ⊤
  rwa [q.atSeed]

theorem properRight (e : q.chooseRight f) :
    Aggregate.loss .right (q.focus f) (q.focusIndex f) q.x.val := by
  change Endpoints.right q.P q.R q.x.val ((q.ordered (q.loss f)).addr (q.seedIndex (q.loss f))) ≠ ⊤
  rw [q.atSeed]
  exact q.right_loss f e

abbrev direct (d : Hand) :=
  Aggregate.cost d (q.focus f) (q.focusIndex f) ≤ Aggregate.rank (q.focus f) (q.focusIndex f) q.V

end Comparison

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, DecidableEq (G i)] [∀ i, Finite (W i)]
variable [∀ i, DecidableEq (W i)]

namespace Presented

variable (h : Presented Γ q) (f : ∀ i, ¬(q i).full)
include h

theorem focus : Chart Γ q (fun i => (q i).focus (f i)) :=
  h.chart (h.toView.loss f)

theorem focusIndex : Num Γ (fun i => ((q i).focusIndex (f i)).val) := by
  have v := h.toView.loss f
  exact (h.positions v).number (fun i => (q i).focusIndex (f i))
    (v.congr fun i => ((q i).atSeed _).symm)

omit [∀ i, DecidableEq (G i)] [∀ i, DecidableEq (W i)] in
theorem chooseRight : Num Γ (fun i => bit ((q i).chooseRight (f i))) :=
  (h.toView.loss f).leftTop h.toView

omit [∀ i, DecidableEq (G i)] in
theorem directOn (d : Hand) (l : Chart Γ q (fun i => (q i).focus (f i)))
    (e : Num Γ (fun i => ((q i).focusIndex (f i)).val)) :
    Num Γ (fun i => bit ((q i).direct (f i) d)) := by
  have a := l.costShown d _ e h
  have b := l.rankShown _ e h
  apply (a.iteLe b (Num.const _ 1) (Num.const _ 0)).congr
  intro i
  by_cases t : (q i).direct (f i) d <;> simp only [Comparison.direct] at t ⊢ <;> simp [bit,t]

end Presented

end GI.RAM.Auxiliary.SingleExponential.Components
