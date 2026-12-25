module

public import Isomorphism.LogSquared.FrameRAM.BandVisible

@[expose] public section

/-! # Compute the common quotient and the two intersection images -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.Common Blocks Blocks.Sections
namespace Bands

open GI.LogSquared.Wide.Wire.CoordinatePlay
variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A G : α → Type} [∀ i, Ring (A i)] [∀ i, Group (G i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] {M : ∀ i, Layer (A i) (ZMod (p i)) (G i)}
    {d : ∀ i, Data (M i)}

namespace Visible
variable (h : Visible Γ d)
include h

theorem products : Word Γ (fun i => matrix (d i).base (d i).products) := by
  let vs := fun i => (axes (d i).base).gens
  have t := h.operators.extend h.base.width vs h.base.basis
  have n := Elimination.count (xs := vs) h.base.basis
  apply (Elimination.drop_rows (cs := fun i => (axes (d i).base).tests)
    (xs := fun i => vs i ++ (d i).products) h.base.width t n).congr
  intro i
  rw [List.drop_left]

theorem common : Word Γ (fun i => matrix (d i).base (d i).common) :=
  (Map.identity h.base).slice _ h.rows _ h.products

theorem projection : Map Γ (fun i => (d i).base) (fun i => (d i).quotient)
    (fun i => Data.project (M := M i)) :=
  FactorSpace.projection h.base (fun i => (d i).common) (fun i => (d i).common_span) h.common

theorem sectionMap : Map Γ (fun i => (d i).quotient) (fun i => (d i).base)
    (fun i => (d i).sectionMap) :=
  FactorSpace.embedding h.base (fun i => (d i).common) (fun i => (d i).common_span) h.common

theorem bandRows : Word Γ (fun i => matrix (d i).quotient (d i).bandRows) :=
  h.projection.pushRows _ h.rows

theorem points (x : ∀ i, (M i).W) (hx : Word Γ (fun i => vector (d i).base (x i))) :
    Word Γ (fun i => matrix (d i).quotient ((d i).points (x i))) :=
  h.projection.pushRows _ ((Map.identity h.base).slice _ h.rows _ (h.cyclic x hx))

end Visible
end Bands

end GI.LogSquared.FrameRAM
end
