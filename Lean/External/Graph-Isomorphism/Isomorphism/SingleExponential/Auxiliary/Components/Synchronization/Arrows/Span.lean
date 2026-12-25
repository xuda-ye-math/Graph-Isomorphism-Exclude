module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Rows
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Operations

@[expose] public section

/-!
# A displayed sum of translates

The visible operator maps of the inverse representatives act on each
spanning row. The concatenation gives all columns needed to produce
the invariant test space in ambient coordinates.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Position.Batches Module Formula First First.Image GI.Faithful
open GI.RAM.Quartic GI.FiniteAlgebra First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed BasisRAM

variable {α : Type} {Γ : Context α} {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {H E : α → Type} [∀ i, Group (H i)] [∀ i, Ring (E i)]
    [∀ i, Algebra (ZMod (p i)) (E i)] {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (E i)}
    (a : ∀ i, H i →* E i ≃ₐ[ZMod (p i)] E i) (l : ∀ i, List (H i))
    (hl : Num Γ (fun i => (l i).length))

include hl in
theorem translatesWord (xs : ∀ i, List (E i)) (hx : Word Γ (fun i => matrix (b i) (xs i)))
    (m : BasisRAM.Map (Γ.bindFin fun i => (l i).length)
      (fun z => b z.1) (fun z => b z.1)
      (fun z => (a z.1 ((l z.1).get z.2)⁻¹).toLinearMap)) :
    Word Γ (fun i => matrix (b i) (translateRows (a i) (xs i) (l i))) := by
  have y := m.pushRows (fun z => xs z.1) (hx.liftFin fun i => (l i).length)
  exact restore (Archive.flatMap (f := fun i => vector (b i)) l
    (fun i g => (xs i).map (a i g⁻¹).toLinearMap) hl (archive m.target y))

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
