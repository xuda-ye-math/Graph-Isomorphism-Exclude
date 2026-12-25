module

public import Isomorphism.LogSquared.FrameRAM.ColumnSelect
public import Isomorphism.LogSquared.FrameRAM.ColumnBand

@[expose] public section

/-! # Read a selected column in prime coordinates or one of its extension-field entries -/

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
variable (h : Visible Γ b c s) (xs : ∀ i, List (Z i))
    (hw : Word Γ (fun i => matrix (b i) (xs i)))
include h hw

variable (r : ∀ i, Fin (ExtensionRows.select (K i) ((xs i).map (s i).pull)).length)
    (hr : Num Γ (fun i => (r i).val))
include hr

theorem selectedRow : Word Γ (fun i => row ((s i).probes (b i)).tests
    ((ExtensionRows.select (K i) ((xs i).map (s i).pull)).get (r i))) :=
  Elimination.row_at h.space.width (h.selected xs hw) hr

theorem selectedVector : Word Γ (fun i =>
    vector (ExtensionRows.tower (c i) ((s i).ordered (b i) (K i)))
      ((ExtensionRows.select (K i) ((xs i).map (s i).pull)).get (r i))) :=
  h.inverse _ ((h.selectedRow xs hw r hr).congr fun i => (s i).measured _ _)

theorem selectedEntry (l : ∀ i, Fin (finrank (K i) (C i))) (hl : Num Γ (fun i => (l i).val)) :
    Word Γ (fun i => vector (c i) (((s i).ordered (b i) (K i)).repr
      ((ExtensionRows.select (K i) ((xs i).map (s i).pull)).get (r i)) (l i))) :=
  h.coordinates.coefficient (h.selectedRow xs hw r hr) hl

end Visible
end Multiplicity

end GI.LogSquared.FrameRAM
end
