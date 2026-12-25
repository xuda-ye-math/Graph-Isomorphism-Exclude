module

public import Isomorphism.LogSquared.CoordinateRAM.SlotRows

@[expose] public section

/-! # Obtain the ring operations and the extension field action in the slot frame -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.RAM.First.Quartic.Inflation.Affine
open scoped _root_.Classical

variable {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, GI.Vector.Affine.Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

open GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination


include h ha
theorem slotRing :
    Nonunit.Visible Γ (fun i => SlotFrame.frame (C i) (a i)) := by
  refine ⟨h.data.prime,slotSize h a ha,?_,?_⟩
  · apply slotPull h a ha (fun _ => 1)
    exact h.data.endOne.congr fun i => congrArg (row (M i).coords.endomorphisms.tests)
      (SlotFrame.unit (C i) (a i)).symm
  intro β Δ e inc x y hx hy
  let r := fun z => a (e z)
  let H := h.weaken inc
  apply slotPull H r (ha.weaken inc) (fun z => x z * y z)
  have ux := slotPush H r (ha.weaken inc) x hx
  have uy := slotPush H r (ha.weaken inc) y hy
  exact (H.data.endMul _ _ ux uy).congr fun z =>
    congrArg (row (M (e z)).coords.endomorphisms.tests)
      (SlotFrame.mul (C (e z)) (r z) (x z) (y z)).symm

theorem slotSpace :
    ScalarSpace Γ (fun i => (C i).scalarBasis)
      (fun i => Coordinates.fromBasis (SlotFrame.frame (C i) (a i))) := by
  refine ⟨h.data.scalarBasis C,(slotRing h a ha).width,?_⟩
  intro β Δ e inc u x hu hx
  let r := fun z => a (e z)
  let H := h.weaken inc
  apply slotPull H r (ha.weaken inc) (fun z => u z • x z)
  have ux := slotPush H r (ha.weaken inc) x hx
  have uc := H.data.scalarMatrix (fun z => C (e z)) u hu
  exact (H.data.endMul _ _ uc ux).congr fun z =>
    congrArg (row (M (e z)).coords.endomorphisms.tests)
      (SlotFrame.scale (C (e z)) (r z) (x z) (u z)).symm

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
