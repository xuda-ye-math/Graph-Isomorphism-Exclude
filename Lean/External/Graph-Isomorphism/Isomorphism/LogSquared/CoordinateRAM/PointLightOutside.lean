module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightDomain

@[expose] public section

/-! # Filter the identity anchors for a support computation -/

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

variable {I : ∀ i, Finset (x i).X}

abbrev base (a : PointBoard) (y : Finset a.X) :=
  (a.positions.filter fun k => decide (k ∉ y)).map a.D.lifted.identityPoint

theorem outside_filter {X : Type} [Fintype X] [DecidableEq X] (l : List X) (I : Finset X) :
    (l.filter fun z => decide (z ∈ Iᶜ)) = l.filter fun z => decide (z ∉ I) := by
  simp only [Finset.mem_compl]

theorem outsideMarks (h : CoverTests Γ x) (s : Shown Γ x I) :
    Word Γ (fun i => Codec.nat.list.put
      ((base (x i) (I i)).map fun p => ((x i).ordered.symm p).val)) := by
  apply (Prime.select_values (A := fun i => deck (x i)) (Prime.complement s)
    (fun i => mark (x i)) (marks h)).congr
  intro i
  simp only [base,GI.Tables.Subset.Domain.inside,List.map_map,deck,places]
  erw [outside_filter]
  rfl

variable [∀ i, Fintype (x i).I] {r : α → ℕ}
    (l : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p)

theorem orderedPoints (h : Lengths Γ x) :
    Word Γ (fun i => Codec.nat.list.put
      ((data (x i) (l i)).domain.points.map fun p => ((x i).ordered.symm p).val)) :=
  SelectionRAM.numbered_points (fun i => (x i).ordered.symm)
    (fun i => (data (x i) (l i)).domain.points) h.total
    (fun i => domain_ordered (x i) (l i))

end CutRow
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
