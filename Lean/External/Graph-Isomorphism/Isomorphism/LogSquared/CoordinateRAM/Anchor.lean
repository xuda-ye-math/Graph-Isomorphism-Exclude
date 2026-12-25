module

public import Isomorphism.LogSquared.CoordinateRAM.SubsetVisible
public import GIReduce.LogSquared.Coordinates.ExtraCount

@[expose] public section

/-! # Recover the first slot and its transport in the full active action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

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

include h ha
theorem orbitData :
    Spectral.At Γ (fun i => (C i).activeRows)
      (fun i => (orbits (C i)).embed ((orbits (C i)).kind (a i))) ∧
    Scan.Table Γ (fun i => u i ((orbits (C i)).transport (a i))) := by
  let π := fun i => (C i).activePerm
  let s := fun i => (M i).gens
  have ord := fun i => (C i).activeRows_spec
  exact ⟨GI.RAM.First.Quartic.OrbitScan.anchor (π := π) (a := a) (u := u) (h.activeMoves a ha) ord h.data.degree h.activeLength s h.data.perms,
    GI.RAM.First.Quartic.OrbitScan.transport (π := π) (a := a) (u := u) (h.activeMoves a ha) ord h.data.degree h.activeLength s h.data.perms⟩

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
