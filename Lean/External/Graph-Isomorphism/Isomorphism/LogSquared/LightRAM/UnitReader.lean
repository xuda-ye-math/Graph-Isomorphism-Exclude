module

public import Isomorphism.LogSquared.LightRAM.UnitMatrices

@[expose] public section

/-! # Read a successful correction from the installed prime unit solver -/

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

open GI.Position.Batches.Context.PrimeSpan
open GI.Position.Batches.Context (coeffAction)
attribute [local instance] Job.primeAlg Job.primeTower Job.rightTower

namespace Visible
variable (h : Visible aux Γ x)
include h

theorem primeAlgebra : Nonunit.Visible Γ (fun i => (x i).coeffBasis) := by
  let _ : ∀ i, FiniteDimensional (ZMod (x i).B.p) (x i).N.V :=
    fun i => Module.Finite.of_basis (tower (x i).B.e (x i).N.b)
  let c := fun i => tower (x i).B.e (x i).N.b
  have n := h.data.n.mul h.field.size
  exact Span.algebra (fun i => (x i).native) (fun i => (x i).coeffBasis)
    (fun i => (x i).coeffRep) h.data.prime (h.data.m.mul h.field.size)
    (Nonunit.basis_width c n) (Nonunit.basis_rows c h.data.prime n) h.primeMatrices
    (fun i => (x i).coeffFaithful (h.valid i).faithful)

theorem applyCoefficient (u : ∀ i, (x i).N.Cᵐᵒᵖ) (v : ∀ i, (x i).N.V)
    (hu : Word Γ (fun i => (x i).coeffRow (u i)))
    (hv : Word Γ (fun i => Elimination.row (x i).native.tests (v i))) :
    Word Γ (fun i => Elimination.row (x i).native.tests (u i • v i)) := by
  let _ : ∀ i, FiniteDimensional (ZMod (x i).B.p) (x i).N.V :=
    fun i => Module.Finite.of_basis (tower (x i).B.e (x i).N.b)
  let c := fun i => tower (x i).B.e (x i).N.b
  have n := h.data.n.mul h.field.size
  exact Span.multiply (fun i => (x i).native) (fun i => (x i).coeffBasis)
    (fun i => (x i).coeffRep) h.data.prime (h.data.m.mul h.field.size)
    (Nonunit.basis_width c n) (Nonunit.basis_rows c h.data.prime n) h.primeMatrices u v hu hv

theorem unitInput (l t : ∀ i, List (x i).N.V)
    (hl : Word Γ (fun i => (x i).rows (l i))) (ht : Word Γ (fun i => (x i).rows (t i))) :
    UnitRAM.Input Γ (fun i => (x i).unitJob (l i) (t i)) := by
  refine ⟨h.primeAlgebra,h.data.n.mul h.field.size,h.expandSpan l hl,h.expandSpan t ht,?_⟩
  intro β Δ e k he u v hu hv
  exact (h.pull e k he).applyCoefficient u v hu hv

theorem readUnit (l t : ∀ i, List (x i).N.V)
    (hl : Word Γ (fun i => (x i).rows (l i))) (ht : Word Γ (fun i => (x i).rows (t i)))
    (g : ∀ i, (x i).N.A.ambient) (hg : Scan.Table Γ (fun i => (x i).amb (g i)))
    (u : ∀ i, (x i).N.Cˣ)
    (hu : ∀ i, (x i).N.D.primeCorrection (x i).B.e (x i).N.a (x i).N.b
      (l i) (t i) (g i) = some (u i)) :
    Word Γ (fun i => (x i).coeffRow (op (u i).val)) := by
  have w := UnitRAM.serves (h.unitInput _ t (h.movedSpan l hl g hg) ht)
  apply (w.drop (Num.const _ 1)).congr
  intro i
  unfold UnitRAM.Job.reply
  rw [← (x i).primeRaw_eq,hu i]
  rfl

end Visible

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
