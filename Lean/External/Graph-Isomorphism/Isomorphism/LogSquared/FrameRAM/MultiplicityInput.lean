module

public import Isomorphism.LogSquared.FrameRAM.MultiplicityBand

@[expose] public section

/-! # All scaled matrix cells on the quotient band are computable in the ticket context -/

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

open GI.LogSquared.FrameRAM.Splitting Splitting.Reduction
attribute [local instance] finiteResidue
variable [∀ i, Finite (A i)]
    (a : Nonunit.Visible Γ (fun i => (d i).algebra))
    {j : ∀ i, Index (reducedBasis (d i).algebra)} (hj : Num Γ (fun i => (j i).val))
include a hj

theorem cells :
    letI : ∀ i, Module (Motion.ProductRing (plan (d i).algebra).K
        (plan (d i).algebra).degree) (Motion.band (M i)) := fun i => (d i).over
    Multiplicity.Cells Γ (Z := fun i => Motion.band (M i))
      (fun i => (plan (d i).algebra).K) (fun i => (plan (d i).algebra).degree)
      (fun i => (d i).basis) j (fun i => (plan (d i).algebra).fieldBasis (j i)) := by
  let _ : ∀ i, Module (Motion.ProductRing (plan (d i).algebra).K
      (plan (d i).algebra).degree) (Motion.band (M i)) := fun i => (d i).over
  refine ⟨h.embed.source,fields a hj,degrees a hj,?_⟩
  intro β Δ e inc r s u v hr hs hu hv
  have w := readSingle (a.weaken inc) (j := fun i => j (e i)) (hj.weaken inc) r s hr hs u hu
  have t := (h.pull inc).scalar
    (fun i => Reduction.single (d (e i)).algebra (j (e i)) (r i) (s i) (u i)) w v hv
  exact t.congr fun i => congrArg (vector (d (e i)).basis)
    ((d (e i)).cell _ _ _ _ _).symm

end Visible
end Bands

end GI.LogSquared.FrameRAM
end
