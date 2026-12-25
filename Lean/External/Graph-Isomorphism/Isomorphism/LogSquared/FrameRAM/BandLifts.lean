module

public import Isomorphism.LogSquared.FrameRAM.BandMaps

@[expose] public section

/-! # Compute both actions on the quotient band through arbitrary linear representatives -/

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
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    [Algebra (ZMod p) A] {M : Layer A (ZMod p) G}
namespace Data
variable (d : Data M)

abbrev raise (v : Motion.band M) : M.W := d.sectionMap v.val

theorem projected (v : Motion.band M) : (Sections.cut M.band).mkQ (d.raise v) = v.val :=
  GI.Auxiliary.Radical.Space.right d.base d.common d.common_span v.val

theorem scalar (a : A) (v : Motion.band M) :
    (Sections.cut M.band).mkQ (a • d.raise v) = (a • v).val := by
  rw [map_smul,d.projected]
  rfl

theorem move (g : G) (v : Motion.band M) :
    (Sections.cut M.band).mkQ (M.action.act g (d.raise v)) =
      ((Motion.bandAction M).act g v).val := by
  rw [← M.action.down_mk (M.action.stable_cut M.stable),d.projected]
  rfl

end Data
end Bands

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

theorem raise (v : ∀ i, Motion.band (M i))
    (hv : Word Γ (fun i => vector (d i).basis (v i))) :
    Word Γ (fun i => vector (d i).base ((d i).raise (v i))) :=
  h.sectionMap.apply _ (h.embed.apply v hv)

theorem lower (x : ∀ i, (M i).W) (v : ∀ i, Motion.band (M i))
    (e : ∀ i, (Sections.cut (M i).band).mkQ (x i) = (v i).val)
    (hx : Word Γ (fun i => vector (d i).base (x i))) :
    Word Γ (fun i => vector (d i).basis (v i)) :=
  h.embed.back (fun i => (Data.space (M i)).subtype_injective) v
    ((h.projection.apply x hx).congr fun i => congrArg (vector (d i).quotient) (e i))

end Visible
end Bands

end GI.LogSquared.FrameRAM
end
