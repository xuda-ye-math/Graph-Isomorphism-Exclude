module

public import Isomorphism.LogSquared.CoordinateRAM.PolarImage

@[expose] public section

/-! # Read the ambient matrix of an elementary row by its columns -/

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

variable {B : α → Format} {m : α → ℕ}
    {x y : ∀ i, Fin (m i) → (B i).K} {u : ∀ i, (B i).K}
variable {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (B i).K}
    {g : ∀ i, GI.Orthogonal.omegaGroup (quadratic (A i))}

open GI.LogSquared.Classical GI.RAM.First.Affine.Chart

theorem rowGrid (s : Space Γ B m) (a : Grid Γ B m A) (hx : Line Γ B m x)
    (hy : Line Γ B m y) (hg : ∀ i, Polar.IsRow (quadratic (A i)) (x i) (y i) (g i)) :
    Grid Γ B m (fun i => (omegaCoords (A i) (g i)).val.val) := by
  let T := fun i => (omegaCoords (A i) (g i)).val.val
  have t : Grid Γ B m (fun i => (T i).transpose) := by
    apply ModelPlay.grid s.dim
    apply Word.congr (rowImage (g := fun z => g z.1) (s.lift m) (a.lift m)
      (hx.lift m) (hy.lift m) (fun z => hg z.1) s.identity.rows)
    intro z
    exact congrArg (packRow (B z.1).pack) (coordinateColumn (A z.1) (g z.1) z.2)
  exact t.transpose s

theorem omegaEntry (B : Format) {m : ℕ} (M : Matrix (Fin m) (Fin m) B.K)
    (g : GI.Orthogonal.omegaGroup (quadratic M)) :
    (omegaMap B M).matrix (omegaCoords M g) = (omegaCoords M g).val.val := rfl

theorem inverseTableRow {D : α → Presentation} {d : α → ℕ}
    {f : ∀ i, RepresentationOf (B i) (d i) (D i)}
    (h : CoordinateTable Γ B d D f) (x : ∀ i, (D i).G)
    (w : Grid Γ B d (fun i => (f i).matrix (x i))) :
    Scan.Table Γ (fun i => (D i).act ((x i)⁻¹)) := by
  simp only [map_inv]
  exact (h.permutation (x := x) w).inv (modelList h).degree

theorem rowPermutation (s : Space Γ B m) (a : Grid Γ B m A) (pos : ∀ i, 0 < m i)
    (hx : Line Γ B m x) (hy : Line Γ B m y)
    (hg : ∀ i, Polar.IsRow (quadratic (A i)) (x i) (y i) (g i)) :
    Scan.Table Γ (fun i => (ModelPlay.omegaGroup (B i) (A i)).act ((omegaCoords (A i) (g i))⁻¹)) := by
  let w := a.orthogonal s pos
  refine inverseTableRow w (fun i => omegaCoords (A i) (g i)) ?_
  simp only [omegaEntry]
  exact rowGrid s a hx hy hg

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
