module

public import Isomorphism.LogSquared.LightRAM.RowSpace

@[expose] public section

/-! # Expand and contract vectors in the retained space without changing basis order -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay

open PointBoard.Correction
attribute [local instance] Job.baseModule Job.baseTower

open GI.Position.Batches
attribute [local instance] Job.primeAlg Job.primeTower Job.rightTower

attribute [local instance] RowCut.subModule RowCut.subTower
namespace View
variable {b : α → RowCut} (h : View aux Γ b)
include h

theorem k : Num Γ (fun i => (b i).k) :=
  Elimination.count (cs := fun i => (b i).x.native.tests) (xs := fun i => (b i).rs) h.sourceSpan

theorem size : Num Γ (fun i => (b i).k * (b i).x.B.k) := h.k.mul h.visible.field.size

theorem width : Num Γ (fun i => (b i).rows.tests.length) :=
  Nonunit.basis_width (fun i => (b i).subPrime) h.size

theorem basis : Word Γ (fun i => Elimination.rows (b i).rows.tests (b i).rows.gens) :=
  Nonunit.basis_rows (fun i => (b i).subPrime) h.visible.data.prime h.size

theorem expanded : Word Γ (fun i => (b i).x.rows ((b i).rows.gens.map (b i).inclusion)) :=
  (h.visible.expandSpan _ h.sourceSpan).congr fun i => congrArg (b i).x.rows (b i).expanded.symm

theorem ambientWidth : Num Γ (fun i => (b i).x.native.tests.length) :=
  Nonunit.basis_width (fun i => tower (b i).x.B.e (b i).x.N.b)
    (h.visible.data.n.mul h.visible.field.size)

theorem expand (v : ∀ i, (b i).U) (hv : Word Γ (fun i => (b i).row (v i))) :
    Word Γ (fun i => (b i).x.vector (v i).val) :=
  (Nonunit.push (fun i => (b i).inclusion) (fun i => (b i).x.native) (fun i => (b i).subPrime)
    h.visible.data.prime h.ambientWidth h.size h.expanded v hv).congr
    fun i => ((b i).x.vector_eq (v i).val).symm

theorem contract (v : ∀ i, (b i).U) (hv : Word Γ (fun i => (b i).x.vector (v i).val)) :
    Word Γ (fun i => (b i).row (v i)) :=
  Nonunit.pull (fun i => (b i).inclusion) (fun i => (b i).x.native) (fun i => (b i).subPrime)
    h.visible.data.prime h.ambientWidth h.size h.expanded
    (fun _ => Subtype.val_injective) v (hv.congr fun i => (b i).x.vector_eq _)

end View

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
