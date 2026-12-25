module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightOutside

@[expose] public section

/-! # Run the ordered pointwise stabilizer for an arbitrary displayed support -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

namespace CutRow
variable {b : α → CutRow}


open GI.Position.Equalizer GI.Position.WreathAction

section
variable (a : PointBoard) [Fintype a.I] {r : ℕ} (h : LinearLayout a.A a.w a.u r a.p)

abbrev view := SelectionRAM.view (data a h).domain.action (data a h).domain.injective
  a.ordered.symm

abbrev support (I : Finset a.X) := a.D.lifted.supported (data a h).domain
  (data a h).positions (data a h).ambient I

end

variable [∀ i, Fintype (x i).I] {r : α → ℕ}
    (l : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p)

theorem supportList (h : CoverTests Γ x)
    (g : PermList Γ (fun i => (data (x i) (l i)).ambient.map (x i).fullAction))
    (I : ∀ i, Finset (x i).X) (s : Shown Γ x I) :
    PermList Γ (fun i => (support (x i) (l i) (I i)).map (x i).fullAction) :=
  Atom.Pointwise.fastPointwise (Γ := Γ) (fun i => view (x i) (l i))
    (fun i => (data (x i) (l i)).ambient) (fun i => base (x i) (I i))
    (fun i => (data (x i) (l i)).domain.points)
    h.toLengths.total g (outsideMarks h s) (orderedPoints l h.toLengths)

end CutRow
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
