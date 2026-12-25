module

public import Isomorphism.LogSquared.FrameRAM.BandSpace

@[expose] public section

/-! # Coordinate embedding and both endpoint lists in the restricted band -/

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

theorem embed : Map Γ (V := fun i => Data.space (M i)) (fun i => (d i).basis)
    (fun i => (d i).quotient) (fun i => (Data.space (M i)).subtype) :=
  h.projection.target.embedded (fun i => Data.space (M i)) (fun i => (d i).bandRows)
    (fun i => (d i).band_span) h.bandRows

theorem inside (X : ∀ i, Submodule (A i) (M i).W) (x : ∀ i, (M i).W)
    (e : ∀ i, X i = Submodule.span (A i) {x i})
    (hx : Word Γ (fun i => vector (d i).base (x i))) :
    Word Γ (fun i => matrix (d i).basis ((d i).within (X i) (x i) (e i))) :=
  h.embed.pullRows (fun i => (Data.space (M i)).subtype_injective)
    (fun i => (d i).within (X i) (x i) (e i))
    ((h.points x hx).congr fun i =>
      congrArg (matrix (d i).quotient) ((d i).within_map (X i) (x i) (e i)).symm)

theorem source (hx : Word Γ (fun i => vector (d i).base (M i).point)) :
    Word Γ (fun i => matrix (d i).basis ((d i).within (M i).left (M i).point (M i).cyclic)) :=
  h.inside _ _ (fun i => (M i).cyclic) hx

theorem target (hy : Word Γ (fun i => vector (d i).base (M i).target)) :
    Word Γ (fun i => matrix (d i).basis ((d i).within (M i).right (M i).target (M i).cyclic')) :=
  h.inside _ _ (fun i => (M i).cyclic') hy

end Visible
end Bands

end GI.LogSquared.FrameRAM
end
