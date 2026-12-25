module

public import Isomorphism.LogSquared.FrameRAM.GradeAccess

@[expose] public section

/-! # Use prime coordinates on the actual source span at each depth -/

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
variable {b : Sheet} (x : b.Mark) (s : List b.group) (hs : listGroup s = locker x)

abbrev primeRows (v : b.U) := ExtensionRows.expand b.node.B.field (b.images s v)

include hs in
theorem prime_span (v : b.U) :
    rowSpan b.node.Z (primeRows s v) =
      (Submodule.span (corner x)ᵐᵒᵖ {v}).restrictScalars b.node.Z := by
  rw [primeRows,expand_span,b.images_span s _ x hs,← Blocks.Operators.span_eq]
  rfl

def window (j : ℕ) : Powers.Window b.node.p (corner x)ᵐᵒᵖ b.U where
  n := b.k * b.node.B.e
  base := b.subPrime
  rad := jac x s hs
  radical := jac_span x s hs
  x := b.origin
  xs := primeRows s b.origin
  cyclic := prime_span x s hs b.origin
  depth := j


variable {b : α → Sheet} {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark}
    {t : ∀ i, (b i).group} {s : ∀ i, List (b i).group}

theorem Problem.access (h : Problem Γ w x t s) (d : Read Γ b) {j : α → ℕ} (hj : Num Γ j) :
    Powers.Window.Access Γ (fun i => window (x i) (s i) (h.exact i) (j i)) := by
  refine ⟨⟨d.data.field.prime,d.k.mul d.data.field.size⟩,
    h.level d (hj.add (Num.const Γ 1)),h.level d hj,?_⟩
  exact (LightRAM.AlgebraRound.fieldSpace (fun i => (b i).subBasis)
    d.data.field d.k).expand h.source

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
