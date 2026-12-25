module

public import Isomorphism.LogSquared.CoordinateRAM.RowCut

@[expose] public section

/-! # Charge the search and the branch generators at the observable size -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule

variable {y : α → ChiefJob}
    (h : ChartData Γ y) (l : Columns Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))

open GI.RAM.First

include h in
theorem upperRead : Num Γ (fun b => upper (y b)) :=
  (Cap.fixed_power h.size 458).mul (Cap.fixed_power h.size sourcePower)

include h l hi

theorem rowScan (test : ReadsCut) :
    PermList Γ (fun b => (rowReps (y b) (i b)).map (rowAct (y b) (i b))) ∧
    PermList Γ (fun b => (rowGens (y b) (i b)).map (rowAct (y b) (i b))) := by
  let K := fun b => (Native.original (y b).D (y b).covers (y b).main
    (atRow (y b) (i b))).limit (y b).covers (y b).main (orbits (y b).D)
  let f := fun b => rowAct (y b) (i b)
  let s := fun b => initialRows (y b) (i b)
  let t := fun b => rowTest (y b) (i b)
  have ok := fun b => rowTest_iff (y b) (i b)
  have hs := rowGenerators h l i hi
  have hn := upperRead h
  have bound := fun b => (scanBound (y b) (i b)).trans (allowance_le (y b))
  constructor
  · apply Word.congr (Solvable.Selection.tails_word K f s t ok h.data.degree hn hs bound (rowMatches h l i hi test))
    exact fun b => congrArg (Codec.permutation _).list.put
      (congrArg (List.map (f b)) (exactScan (y b) (i b)).1)
  apply Word.congr (Solvable.Selection.small_word K f s t ok h.data.degree hn hs bound (rowMatches h l i hi test))
  exact fun b => congrArg (Codec.permutation _).list.put
    (congrArg (List.map (f b)) (exactScan (y b) (i b)).2)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
