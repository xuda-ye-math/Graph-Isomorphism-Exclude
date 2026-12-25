module

public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Narrow

@[expose] public section

/-!
# Complete physical routing at a proper endpoint

Only three bits can select a branch. They indicate which endpoint
is proper, whether the direct condition fits and, when needed,
whether the aggregate colors agree everywhere.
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

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, Finite (W i)] {m : α → ℕ}
variable [∀ i, Finite (G i)] [∀ i, DecidableEq (G i)] [∀ i, DecidableEq (W i)]

namespace Known

variable (v : Known Γ q) (S : SmallTable.Solver)
    (hb : Num Γ (fun i => 2^(Fintype.card (X i))))
    (f : ∀ i, ¬(q i).full) (d : Hand) (e : ∀ i, (q i).individual)
    (b : ∀ i, Aggregate.loss d ((q i).focus (f i)) ((q i).focusIndex (f i)) (q i).x.val)
    (h : ∀ i, (q i).Capacity (m i))

include v
include hb

theorem selectAt :
    Dispatched Γ q (fun i => (q i).selectAt (f i) d (e i) (b i) (h i) S) := by
  let P := fun i => (q i).direct (f i) d
  have r := v.toPresented.focus f
  have ha := v.toPresented.focusIndex f
  apply Dispatched.branch P (v.toPresented.directOn f d r ha)
  · let g := @Subtype.val α P
    have k := (r.reindex g).direct (v.reindex g) (fun i => (q (g i)).focusIndex (f (g i)))
      d (fun i => e (g i)) (fun i => b (g i))
    apply Dispatched.congr (Dispatched.selected d _ (fun i : Subtype P =>
      direct_paid d _ _ ((q (g i)).witnesses (e (g i))) (b (g i)) _
        (q (g i)).invariant ((q (g i)).rank.le.trans (h (g i)).space) i.property) k)
    intro i
    rw [Comparison.selectAt,dite_eq_left i.property]
  · let g := @Subtype.val α fun i => ¬P i
    apply Dispatched.congr ((v.reindex g).narrow S (hb.reindex g) (fun i => f (g i)) d
      (fun i => e (g i)) (fun i => b (g i)) (fun i => h (g i)) (fun i => i.property))
    intro i
    rw [Comparison.selectAt,dite_eq_right i.property]

theorem select : Dispatched Γ q (fun i => (q i).select (f i) (e i) (h i) S) := by
  let P := fun i => (q i).chooseRight (f i)
  apply Dispatched.branch P (v.toPresented.chooseRight f)
  · let g := @Subtype.val α P
    apply Dispatched.congr ((v.reindex g).selectAt S (hb.reindex g) (fun i => f (g i))
      .right (fun i => e (g i))
      (fun i => (q (g i)).properRight (f (g i)) i.property) (fun i => h (g i)))
    intro i
    rw [Comparison.select,dite_eq_left i.property]
  · let g := @Subtype.val α fun i => ¬P i
    apply Dispatched.congr ((v.reindex g).selectAt S (hb.reindex g) (fun i => f (g i))
      .left (fun i => e (g i))
      (fun i => (q (g i)).properLeft (f (g i)) i.property) (fun i => h (g i)))
    intro i
    rw [Comparison.select,dite_eq_right i.property]

end Known
end GI.RAM.Auxiliary.SingleExponential.Components
