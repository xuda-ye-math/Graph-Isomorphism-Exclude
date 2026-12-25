module

public import Isomorphism.LogSquared.FrameRAM.GradeArrow
public import Isomorphism.LogSquared.FrameRAM.GradePermutation

@[expose] public section

/-! # Carry the displayed problem and quotient numbering through a nested scan -/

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

attribute [local instance] oppositeRing oppositeGroup oppositeAlg opScalars opModule opTower
  coreRing coreGroup

open GI.LogSquared.Positions GI.Service
attribute [local instance] finiteSpace Blocks.Operators.tower
  Blocks.Operators.finiteOp Blocks.Operators.spaceFinite
variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}
    {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark} {t : ∀ i, (b i).group}
    {u : ∀ i, Numbering (x i)} {s : ∀ i, List (b i).group}
    {ys : ∀ i, List (b i).node.Y}

variable {β : Type} {Δ : Formula.Context β} {e : β → α}

theorem Problem.pull (h : Problem Γ w x t s) (inc : Inclusion Γ Δ e) :
    Problem Δ (b := b ∘ e) (fun i => w (e i)) (fun i => x (e i))
      (fun i => t (e i)) (fun i => s (e i)) :=
  ⟨Word.weaken h.generators inc,fun i => h.exact (e i),h.operators.weaken inc,
    h.source.weaken inc,h.target.weaken inc⟩

theorem Projected.pull (h : Projected Γ D w x t u) (inc : Inclusion Γ Δ e) :
    Projected Δ (b := b ∘ e) (l := fun i => l (e i)) (fun i => D (e i))
      (fun i => w (e i)) (fun i => x (e i)) (fun i => t (e i)) (fun i => u (e i)) :=
  by
    have z := Word.weaken h.stabilizer inc
    have v := Word.weaken h.rows inc
    exact ⟨⟨h.toDisplay.pull inc,h.mark.weaken inc,Word.weaken h.tail inc,z⟩,
      h.width.weaken inc,v⟩

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
