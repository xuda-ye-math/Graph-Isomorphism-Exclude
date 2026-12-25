module

public import Isomorphism.LogSquared.CoordinateRAM.OmegaAccess

@[expose] public section

/-! # Compute the dual row actions from the winning quadratic presentation -/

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

variable (main : ∀ _ : α, GI.CFSG)
    (hp : Num Γ (fun i => (Scales.mk (d i)).P))
    (plain : ∀ i, ¬compress (C i) (a i))
open GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
variable [∀ i, Nontrivial (M i).V]
open GI.LogSquared.Wide.Wire.ModelPlay

variable {B : α → Format} {n : α → ℕ} 
    {A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (B i).K}
    (s : Space Γ B n) (z : Grid Γ B n A) (pos : ∀ i, 0 < n i)
    (e : ∀ i, let _ := (C i).factorEq (a i)
      Decoded (table (C i) (a i)).all (ModelPlay.omegaGroup (B i) (A i)).table)

open GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
theorem imageInverse {D : α → Presentation} {G : α → Type} [∀ i, Group (G i)]
    (f : ∀ i, G i →* (D i).G) (g : ∀ i, G i)
    (w : Scan.Table Γ (fun i => (D i).act (f i (g i))⁻¹)) :
    Scan.Table Γ (fun i => (D i).act (f i (g i)⁻¹)) := by
  simp only [map_inv] at w ⊢
  exact w

include h ha hp plain s z pos

theorem decodedOmega :
    PolarPlay.RowAccess Γ (fun i => (C i).scalarBasis) (fun i => SlotFrame.display (C i) (a i))
      (fun i => LinearMap.id (R := (B i).K)) (fun i => quadratic (A i))
      (fun i => (dualAction (GI.LogSquared.Coordinates.Native.image (C i) (a i) (main i))).comap
        (toInner ((e i).readout.comp (omegaCoords (A i)).toMonoidHom)
          ((C i).movingAut_full (a i)))) := by
  refine PolarPlay.omegaAccess s z pos _ ?_
  intro β Δ l inc g hg
  let v := z.orthogonal s pos
  have hh := imageInverse (D := fun j => ModelPlay.omegaGroup (B (l j)) (A (l j)))
    (G := fun j => GI.Orthogonal.omegaGroup (quadratic (A (l j))))
    (fun j => (omegaCoords (A (l j))).toMonoidHom) g hg
  exact decodedDual (h.weaken inc) (fun j => a (l j)) (ha.weaken inc)
    (fun j => main (l j)) (hp.weaken inc) (fun j => plain (l j)) (modelPull v inc)
    (fun j => e (l j)) (fun j => omegaCoords (A (l j)) (g j)⁻¹) hh

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
