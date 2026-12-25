module

public import Isomorphism.LogSquared.LightRAM.UnitReader

@[expose] public section

/-! # Recover the aligned target by inverting the corrected projective lift -/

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

variable (g : ∀ i, (x i).N.A.ambient) (u : ∀ i, (x i).N.Cˣ)
    (hg : Scan.Table Γ (fun i => (x i).amb (g i)))
    (hu : Word Γ (fun i => (x i).coeffRow (op (u i).val)))
include hg hu

theorem adjusted (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).vector (v i))) :
    Word Γ (fun i => (x i).vector ((x i).N.D.move (g i) (u i) (v i))) := by
  have w := h.move g hg v hv
  exact (h.applyCoefficient _ _ hu (w.congr fun i => (x i).vector_eq _)).congr
    fun i => ((x i).vector_eq _).symm

theorem adjustedMatrix : Word Γ (fun i => (x i).rows
    ((x i).native.gens.map ((x i).N.D.move (g i) (u i)))) := by
  let c := fun i => tower (x i).B.e (x i).N.b
  let a := fun i => Coordinates.fromBasis (c i)
  let m := fun i => (a i).gens.length
  have rows := Nonunit.basis_rows c h.field.prime (h.data.n.mul h.field.size)
  have width := Nonunit.basis_width c (h.data.n.mul h.field.size)
  have v := Elimination.all_rows (p := fun i => (x i).B.p) (V := fun i => (x i).N.V)
    (cs := fun i => (a i).tests) (xs := fun i => (a i).gens) width rows
  have z := (h.liftFin m).adjusted (fun z => g z.1) (fun z => u z.1)
    (hg.liftFin m) (hu.liftFin m)
    (fun z => (a z.1).gens.get z.2)
    (v.congr fun z => (native_row (x z.1).B.e (x z.1).N.b _).symm)
  exact Elimination.map_rows (p := fun i => (x i).B.p) (V := fun i => (x i).N.V)
    (cs := fun i => (a i).tests) (l := fun i => (a i).gens)
    (fun i => ⇑((x i).N.D.move (g i) (u i))) (Elimination.count rows)
    (z.congr fun i => native_row (x i.1).B.e (x i.1).N.b _)

theorem alignedTarget (v : ∀ i, (x i).N.V)
    (hv : ∀ i, (x i).N.D.move (g i) (u i) (v i) = (x i).N.y) :
    Word Γ (fun i => (x i).vector (v i)) := by
  let c := fun i => tower (x i).B.e (x i).N.b
  let a := fun i => (x i).native
  let T := fun i => ((x i).N.D.move (g i) (u i)).restrictScalars (ZMod (x i).B.p)
  have hn := h.data.n.mul h.field.size
  have d := Nonunit.basis_width c hn
  apply (Operators.inverse a a T (fun i => (x i).N.y) h.data.prime d d
    (Nonunit.basis_rows c h.data.prime hn) (h.adjustedMatrix g u hg hu)
    (h.data.target.congr fun i => (x i).vector_eq _)).congr
  intro i
  rw [← show T i (v i) = (x i).N.y from hv i,LinearEquiv.symm_apply_apply]
  exact ((x i).vector_eq _).symm

end Visible

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
