module

public import Isomorphism.LogSquared.FrameRAM.GradeRing

@[expose] public section

/-! # Use the local algebra itself as a prime algebra with an explicit ordered basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

namespace Sheet
attribute [local instance] subModule subTower slotModule slotTower
open BasisRAM
attribute [local instance] slotAlg

variable {b : Sheet} (x : b.Mark) (s : List b.group)

abbrev localRing := Batch.localAlgebra b.lifts (b.node.inside b.B) b.marks x
abbrev corner := (localRing x).restrictScalars b.node.Z

abbrev generators := ExtensionRows.expand b.node.B.field (b.terms s)

theorem corner_span (hs : listGroup s = locker x) :
    rowSpan b.node.Z (generators s) = (corner x).toSubmodule := by
  rw [generators,expand_span,b.terms_span,hs]
  rfl

def cornerBasis (hs : listGroup s = locker x) : IndexedBasis b.node.Z (corner x) :=
  explicitBasis b.matrixBasis (corner x).toSubmodule (generators s) (corner_span x s hs)

variable {b : α → Sheet} {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark}
    {t : ∀ i, (b i).group} {s : ∀ i, List (b i).group}

theorem Problem.map (h : Problem Γ w x t s) (d : Read Γ b) :
    BasisRAM.Map Γ (fun i => (cornerBasis (x i) (s i) (h.exact i)).2)
      (fun i => (b i).matrixBasis) (fun i => (corner (x i)).toSubmodule.subtype) := by
  have z : Shown Γ (fun i => (b i).matrixBasis) := ⟨d.matrixRing.prime,d.matrixRing.size⟩
  exact z.embedded (fun i => (corner (x i)).toSubmodule) (fun i => Sheet.generators (s i))
    (fun i => corner_span (x i) (s i) (h.exact i)) (d.expandedTerms s h.operators)

theorem Problem.algebra (h : Problem Γ w x t s) (d : Read Γ b) :
    Nonunit.Visible Γ (fun i => (cornerBasis (x i) (s i) (h.exact i)).2) :=
  BasisRAM.restricted d.matrixRing (fun i => (corner (x i)).val)
    (fun _ => Subtype.val_injective) (h.map d)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
