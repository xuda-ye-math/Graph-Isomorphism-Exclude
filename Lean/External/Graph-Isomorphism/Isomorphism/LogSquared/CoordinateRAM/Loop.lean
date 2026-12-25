module

public import Isomorphism.LogSquared.CoordinateRAM.LastDigit

@[expose] public section

/-! # Compute the stationary element from the two orbit transports -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)

open GI.RAM.First.Quartic.Inflation.Affine

include h in
theorem loopTable (g : ∀ b, (y b).N.G)
    (hg : Scan.Table Γ (fun b => (y b).act (g b)))
    (a : ∀ b, (y b).D.activeSlots) (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a) :
    Scan.Table Γ (fun b => (y b).act (Physical.stepAt (y b).D (g b) (a b)).val) := by
  have P := layers h
  have u := (orbitData P _ (P.activePerm a ha g hg)).2
  have v := (orbitData P a ha).2
  apply Word.congr ((u.mul hg h.data.degree).mul (v.inv h.data.degree) h.data.degree)
  intro b
  let O := orbits (y b).D
  change _ = (Codec.permutation _).put ((y b).act
    (O.transport ((y b).D.activePerm (g b) (a b)) * g b * (O.transport (a b))⁻¹))
  rw [map_mul,map_mul,map_inv]

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
