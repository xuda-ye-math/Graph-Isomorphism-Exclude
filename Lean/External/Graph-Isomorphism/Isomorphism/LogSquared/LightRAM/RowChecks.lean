module

public import Isomorphism.LogSquared.LightRAM.RowSaturate
public import Isomorphism.LogSquared.LightRAM.RowCanonical
public import Isomorphism.LogSquared.LightRAM.LinearKernel

@[expose] public section

/-! # Read preserving tests in source order with coordinate varying fastest -/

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
attribute [local instance] RowCut.slotModule RowCut.slotTower

namespace RowCut

theorem listPairs {X Y Z : Type} (l : List X) {n : ℕ} (f : Fin n → Y) (r : X × Y → Z) :
    (l ×ˢ (List.finRange n).map f).map r =
      (List.finRange (l.length*n)).map (fun j => r (l.get j.divNat,f j.modNat)) := by
  rw [pairs]
  conv => lhs; rw [← List.map_get_finRange l]
  change (List.product ((List.finRange l.length).map l.get) ((List.finRange n).map f)).map r = _
  simp only [List.product,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]
  have eq (i : Fin l.length) (j : Fin n) :
      (finProdFinEquiv (i,j)).divNat = i ∧ (finProdFinEquiv (i,j)).modNat = j := by
    exact ⟨congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,j)),
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i,j))⟩
  apply congrArg (fun g => (List.finRange l.length).flatMap g)
  funext i
  apply congrArg (fun g => (List.finRange n).map g)
  funext j
  rw [(eq i j).1,(eq i j).2]

variable (b : RowCut)

abbrev preserved := preservingRows b.x.N.a b.x.N.b b.rs

theorem preserved_span : rowSpan b.x.B.F b.preserved =
    (preserving b.x.N.C b.U).toSubmodule :=
  preservingRows_span b.x.N.a b.x.N.b b.rs b.spans

abbrev lifted := internalRows b.preserved b.preserved_span
abbrev induced := inducedRows b.x.N.a b.x.N.b b.rs b.spans
abbrev restrict := (restrictHom b.x.N.C b.U).toLinearMap

abbrev checks := preservationTests b.x.N.b b.rs b.x.N.C
abbrev number (j : Fin b.checks.length) := Fin.cast
  (preservationTests_length (C := b.x.N.C) b.x.N.b b.rs) j

theorem check_apply (j : Fin b.checks.length) (u : b.x.N.C) :
    b.checks.get j u = b.x.N.b.repr
      (GI.FiniteAlgebra.reduceRows b.rs (Coordinates.fromBasis b.x.N.b).tests
        (op u • b.rs.get (b.number j).divNat)) (b.number j).modNat := by
  let R := GI.FiniteAlgebra.reduceRows b.rs (Coordinates.fromBasis b.x.N.b).tests
  let e := (GI.Position.Batches.Context.coeffAction b.x.B.F b.x.N.C b.x.N.V).toLinearMap.comp
    (opLinearEquiv b.x.B.F).toLinearMap
  let r := fun z : b.x.N.V × (b.x.N.V →ₗ[b.x.B.F] b.x.B.F) =>
    z.2.comp (R.comp ((LinearMap.applyₗ z.1).comp e))
  have h := listPairs b.rs b.x.N.b.coord r
  have w := congrArg (fun l => l[j.val]?) h
  change b.checks[j.val]? = _ at w
  rw [List.getElem?_eq_getElem j.isLt,List.getElem?_map,List.getElem?_eq_getElem
    (show j.val < (List.finRange (b.rs.length * b.x.N.n)).length by rw [List.length_finRange]; exact (b.number j).isLt),
    List.getElem_finRange,Option.map_some,Option.some.injEq] at w
  rw [List.get_eq_getElem,w]
  rfl

end RowCut

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
