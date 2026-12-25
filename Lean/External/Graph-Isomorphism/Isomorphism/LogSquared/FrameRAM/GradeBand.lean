module

public import Isomorphism.LogSquared.FrameRAM.GradeLive

@[expose] public section

/-! # Carry the layer generators into the restricted space in their original order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
namespace Powers.Window
open Blocks Blocks.Sections
variable {p : ℕ} [Fact p.Prime] {A V : Type} [Ring A] [AddCommGroup V]
    [Algebra (ZMod p) A] [Module (ZMod p) V] [Module A V] [IsScalarTower (ZMod p) A V]
    (w : Window p A V)

abbrev slab : Submodule (ZMod p) (V ⧸ w.low.restrictScalars (ZMod p)) :=
  w.band.restrictScalars (ZMod p)

theorem within : w.slab ≤ w.ambient :=
  (Submodule.restrictScalars_le _).mpr le_sup_right

abbrev slabRows : List (V ⧸ w.low.restrictScalars (ZMod p)) := w.layerRows

def bandRows : List w.ambient :=
  w.slabRows.pmap (P := fun x => x ∈ w.ambient) (fun v hv => ⟨v,hv⟩)
    (fun _ hy => w.within (w.layer_span.le (row_mem hy)))

theorem bandRows_map : w.bandRows.map w.ambient.subtype = w.slabRows := by
  rw [bandRows,List.map_pmap]
  exact (List.pmap_eq_map (f := id) _).trans (List.map_id _)

theorem bandRows_span : rowSpan (ZMod p) w.bandRows = w.slab.submoduleOf w.ambient := by
  apply Submodule.map_injective_of_injective w.ambient.subtype_injective
  rw [← row_span_map,bandRows_map,Blocks.Sections.ambient w.within]
  exact w.layer_span

end Powers.Window

open GI.RAM.Auxiliary.SingleExponential BasisRAM
namespace Powers.Window
open Blocks Blocks.Sections

variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A V : α → Type} [∀ i, Ring (A i)] [∀ i, AddCommGroup (V i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, Module (A i) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (A i) (V i)]
    {w : ∀ i, Window (p i) (A i) (V i)}

theorem Access.bandRows (h : Access Γ w) :
    Word Γ (fun i => matrix (w i).basis (w i).bandRows) :=
  h.embed.pullRows (fun i => (w i).ambient.subtype_injective)
    (fun i => (w i).bandRows)
    (h.band.congr fun i => congrArg (matrix (w i).quotient) (w i).bandRows_map.symm)

end Powers.Window

end GI.LogSquared.FrameRAM
end
