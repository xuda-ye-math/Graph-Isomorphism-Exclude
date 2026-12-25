module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Goals
public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Display

@[expose] public section

/-!
# Display of the offset correction

The target witness is the product of the source witness at the
offset and the identity transfer at the destination. Both factors
are available by a single lookup in the leaf family.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Position.Batches Module Formula First First.Image GI.Faithful
open GI.RAM.Quartic GI.FiniteAlgebra First.Quartic.Inflation BasisRAM Ideals Aggregate

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)} {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}
    (h : Listed Γ q d A)
include h

theorem Listed.targetUnit (z : ∀ i, (A i).Index) (hz : Num Γ (fun i => (z i).val))
    (τ : ∀ i, G i) (ht : Scan.Table Γ (fun i => (q i).u (τ i))) :
    Word Γ (fun i => vector ((q i).localBasis d ((A i).c (z i))).2
      (targetUnit (A i).rules (z i) (τ i)).val) := by
  let w := fun i => (A i).action.act (z i) (τ i)
  have l := h.atRow z hz
  have r := h.atRow w (h.action.act z hz τ ht)
  have b := (h.known.toView.localCorner d _ l.center).algebra
  have m := h.known.pull d l.center r.center τ ht (fun i => (A i).rules.step (z i) (τ i))
  have e : Scan.Table Γ (fun i => (q i).u 1) :=
    Word.congr (Scan.Table.identity h.known.degree) fun i => by simp only [map_one]
  have t := h.known.twist d l.center τ (fun _ => 1) ht e
    (fun i => (A i).rules.step (z i) (τ i)) (fun i => ((q i).side d).labels.act_one _)
  exact b.mul _ _ (b.mul _ _ (h.source z hz τ ht) (m.apply _ r.transfer)) t

theorem Listed.offset (z : ∀ i, (A i).Index) (hz : Num Γ (fun i => (z i).val))
    (c : ∀ i, ((q i).side d).Center) (e : ∀ i, (A i).c (z i) = c i)
    (τ : ∀ i, G i) (ht : Scan.Table Γ (fun i => (q i).u (τ i))) :
    Word Γ (fun i => vector ((q i).localBasis d (c i)).2
      (offset (A i).rules (e i) (τ i)).val) := by
  refine (h.targetUnit z hz τ ht).congr fun i => ?_
  generalize c i = r, e i = u
  subst r
  rfl

end GI.RAM.Auxiliary.SingleExponential.Components
