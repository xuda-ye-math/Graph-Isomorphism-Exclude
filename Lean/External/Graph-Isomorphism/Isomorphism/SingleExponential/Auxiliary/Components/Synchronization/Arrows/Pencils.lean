module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Saturate

@[expose] public section

/-!
# Reading the pencil at any displayed leaf

Compute the base space once and take its preimage along the displayed
transporter from the first child. These are the very transporters used
in the mathematical propagation of the pencil.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.Derived
open GI.Position.Batches Module Formula First First.Image GI.Faithful
open GI.RAM.Quartic GI.FiniteAlgebra First.Quartic.Inflation BasisRAM Ideals Aggregate
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.Common

section Preimage

variable {α : Type} {Γ : Context α} {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {E C : α → Type} [∀ i, Ring (E i)]
    [∀ i, Algebra (ZMod (p i)) (E i)] {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (E i)}
    [∀ i, Ring (C i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (C i)}
    {u : ∀ i, E i →ₗ[ZMod (p i)] C i} {V : ∀ i, Submodule (ZMod (p i)) (C i)}

theorem Arrows.preimage (h : BasisRAM.Map Γ b c u) (v : Subbasis Γ c V) :
    Subbasis Γ b (fun i => (V i).comap (u i)) := by
  have y := h.fiber (fun i => Common.rows (c i) (V i)) (CommonRAM.rows v)
  refine reduced h.source _ _ (fun i => ?_) y
  rw [Fiber.span, Common.rows_span]

end Preimage

namespace Listed

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)} {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}
    (h : Listed Γ q d A)
include h

theorem pencils (lin : ∀ i, (A i).Linear)
    (zero : ∀ i, Ring.jacobson ((A i).rules.K (A i).first) = ⊥)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (z : ∀ i, (A i).Index) (hz : Num Γ (fun i => (z i).val)) :
    Subbasis Γ (fun i => ((q i).localBasis d ((A i).c (z i))).2)
      (fun i => ((q i).pencils d (A i) (lin i) (zero i)).T (z i)) := by
  have : ∀ i, Finite (G i) := fun i => Finite.of_injective (q i).π (q i).inj
  have hs := h.baseSpace hb lin zero
  let k := fun i => (A i).first
  have hk : Num Γ (fun i => (k i).val) := Num.const Γ 0
  let l := fun i => (q i).gens
  have hl : ∀ i, listGroup (l i) = ⊤ := fun i => (q i).top
  let g := fun i => Movement.representative (A i).action (A i).trans (l i) (hl i) (k i) (z i)
  have hg := (h.action.movement h.known.degree l hl h.known.labels
    (fun i => (A i).trans) k z hk hz).1
  have t := h.transport k z hk hz g hg
    (fun i => Movement.moves (A i).action (A i).trans (l i) (hl i) (k i) (z i))
  have y := Arrows.preimage t hs
  exact y

end Listed

end GI.RAM.Auxiliary.SingleExponential.Components
