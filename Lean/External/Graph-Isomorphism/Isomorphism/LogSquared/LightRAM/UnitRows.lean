module

public import Isomorphism.LogSquared.LightRAM.UnitJob

@[expose] public section

/-! # Apply the ambient shift before expanding the two lists of rows -/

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

theorem expandSpan (l : ∀ i, List (x i).N.V)
    (hl : Word Γ (fun i => (x i).rows (l i))) :
    Word Γ (fun i => (x i).rows (GI.Position.Batches.Context.PrimeSpan.expand (x i).B.e (l i))) := by
  let b := fun i => (x i).B.e
  let c := fun i => (x i).N.b
  have n := h.data.n
  have hm := Elimination.count (cs := fun i => (x i).native.tests) (xs := l) hl
  let S := fun i => (l i).get
  have d : NativeEntries b c Γ S := FieldFirst.getValues c h.field n l hl
  apply (rowWord b c hm n h.field.size S (digits b c h.field S d)).congr
  intro i
  dsimp only [S,Job.rows,Job.native,b,c]
  rw [expandedBasis,Coordinates.readBasis_eq,Coordinates.readBasis_eq,tower_tests,List.map_get_finRange]
  rfl

theorem movedSpan (l : ∀ i, List (x i).N.V)
    (hl : Word Γ (fun i => (x i).rows (l i)))
    (g : ∀ i, (x i).N.A.ambient) (hg : Scan.Table Γ (fun i => (x i).amb (g i))) :
    Word Γ (fun i => (x i).rows ((x i).N.D.movedRows (l i) (g i))) := by
  let m := fun i => (l i).length
  have hm := Elimination.count (cs := fun i => (x i).native.tests) (xs := l) hl
  have d := Nonunit.basis_width (fun i => tower (x i).B.e (x i).N.b) (h.data.n.mul h.field.size)
  have w := Elimination.row_at (Γ := Γ.bindFin m) (cs := fun z => (x z.1).native.tests)
    (xs := fun z => l z.1) (d.liftFin m) (hl.liftFin m) (i := Sigma.snd) (Num.finIndex Γ m)
  have v := h.pull (Δ := Γ.bindFin m) Sigma.fst some (fun _ _ => rfl)
  apply Elimination.map_rows (p := fun i => (x i).B.p) (V := fun i => (x i).N.V)
    (l := l) (cs := fun i => (x i).native.tests)
    (fun i => ⇑((x i).N.D.action.act (g i)).toLinearMap) hm
  exact (v.move (fun z => g z.1) (hg.liftFin m) (fun z => (l z.1).get z.2)
    (w.congr fun z => ((x z.1).vector_eq _).symm)).congr fun z => (x z.1).vector_eq _

end Visible

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
