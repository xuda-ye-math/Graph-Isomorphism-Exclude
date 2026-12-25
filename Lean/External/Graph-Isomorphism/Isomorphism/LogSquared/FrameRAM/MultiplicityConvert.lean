module

public import Isomorphism.LogSquared.FrameRAM.MultiplicityVisible

@[expose] public section

/-! # Two-way prime coordinates and field coefficients of the computed summand -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM GI.RAM.Quartic.Elimination
namespace Multiplicity

variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {Z C : α → Type} [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (C i)]
    [∀ i, Module (ZMod (p i)) (Z i)] [∀ i, Module (ZMod (p i)) (C i)]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (K i) (C i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (Z i)}
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {s : ∀ i, Summand (p i) (Z i) (C i)}

namespace Visible
variable (h : Visible Γ b c s)
include h

theorem copies : Num Γ (fun i => finrank (K i) (C i)) := h.coordinates.size

theorem embedding :
    BasisRAM.Map Γ (fun i => ExtensionRows.tower (c i) ((s i).ordered (b i) (K i)))
      b (fun i => (s i).push) := by
  refine ⟨⟨h.field.prime,h.copies.mul h.field.size⟩,h.ambient,?_⟩
  apply h.coordinates.columns.congr
  intro i
  rw [Summand.measuredList]
  rfl

theorem inverse (v : ∀ i, C i) (hv : Word Γ (fun i => vector (b i) ((s i).push (v i)))) :
    Word Γ (fun i => vector (ExtensionRows.tower (c i) ((s i).ordered (b i) (K i))) (v i)) :=
  h.embedding.back (fun i => (s i).back.injective) v hv

theorem entry (v : ∀ i, C i) (hv : Word Γ (fun i => vector (b i) ((s i).push (v i))))
    (r : ∀ i, Fin (finrank (K i) (C i))) (hr : Num Γ (fun i => (r i).val)) :
    Word Γ (fun i => vector (c i) (((s i).ordered (b i) (K i)).repr (v i) (r i))) :=
  h.coordinates.coefficient (v := v) (r := r)
    (hv.congr fun i => ((s i).measured _ _).symm) hr

end Visible
end Multiplicity

end GI.LogSquared.FrameRAM
end
