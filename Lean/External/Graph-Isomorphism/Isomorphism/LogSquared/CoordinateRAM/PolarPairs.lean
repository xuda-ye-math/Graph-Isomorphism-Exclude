module

public import Isomorphism.LogSquared.CoordinateRAM.DecodedDual
public import Isomorphism.LogSquared.CoordinateRAM.NaturalRows
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Filter
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images

@[expose] public section

/-! # Read both components of an ordered square without any pairing assumption -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

namespace PolarPlay

open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Wire.ModelPlay
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.Orthogonal QuadraticMap Module

variable {X : α → Type} {l : ∀ i, List (X i)} {f : ∀ i, X i → Bits}

theorem pairViews (h : Archive.Visible Γ f l) :
    Archive.Visible Γ (fun i (z : X i × X i) => f i z.1) (fun i => (l i).product (l i)) ∧
    Archive.Visible Γ (fun i (z : X i × X i) => f i z.2) (fun i => (l i).product (l i)) := by
  let m := fun i => (l i).length
  let k := fun z : Σ i, Fin (m i) => m z.1
  have r : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have t : Inclusion (Γ.bindFin m) ((Γ.bindFin m).bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  constructor
  · apply Archive.Visible.congr
      (Archive.product (f := fun i (z : X i × X i) => f i z.1)
        l l (fun _ => id) h.count h.count (h.entries.weaken t))
    intro i
    simp
    rfl
  · apply Archive.Visible.congr
      (Archive.product (f := fun i (z : X i × X i) => f i z.2)
        l l (fun _ => id) h.count h.count ((h.pull Sigma.fst r.port r.value).entries))
    intro i
    simp
    rfl

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
