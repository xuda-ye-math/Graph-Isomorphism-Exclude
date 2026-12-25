module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreTables

@[expose] public section

/-! # Compute one expanded linear reply on the selected subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq


open GI.RAM.ShortRead

variable {x : α → PointBoard} [∀ i, Fintype (x i).I] {r : α → ℕ}
    (h : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p) (main : ∀ _ : α, CFSG)
    (z : ∀ i, GeneratorCoset (x i).fixedGroup)


open GI.LogSquared.Models GI.LogSquared.Positions.Mixed
variable {F V : α → Type} [∀ i, Field (F i)] [∀ i, AddCommGroup (V i)]
    [∀ i, Module (F i) (V i)] [∀ i, Fact (x i).p.Prime]
    [∀ i, Finite (F i)] [∀ i, Algebra (ZMod (x i).p) (F i)]
    {e n : α → ℕ} (M : ∀ i, LineModel (x i).A (F i) (V i))
    (b : ∀ i, Basis (Fin (n i)) (F i) (V i)) (v w : ∀ i, V i) (t : ∀ i, (x i).upper)
    (c : ∀ _ : α, CoverFacts) (f : ∀ _ : α, PolarFacts)
    (field : ∀ i, Basis (Fin (e i)) (ZMod (x i).p) (F i))


variable (g : ∀ i, branch (z i))
open GI.RAM.Quartic

variable (hc : Nonunit.Visible Γ field) (hn : Num Γ n)
    (hm : Num Γ (fun i => (x i).points.length))
    (hs : PermList Γ (fun i => (selected (x i) (h i) (main i) (z i)).generators.map (perm z i)))
    (a : BothActions M b field Γ)
include hc hn hm hs a

theorem readTail
    (hv : ValueAccess field b Γ v)
    (hw : ValueAccess field b Γ (fun i => destination (x i) (z i) (M i) (w i) (t i) (g i))) :
    Word Γ (fun i => Solvable.reply (innerPerm (x i) (h i) (main i) (z i))
      (linearResult (x i) (h i) (main i) (z i) (M i) (b i) (v i) (w i) (t i) (field i) (g i))) :=
  answerWord h main z M b v w t field g
    (callInput h main z M b v w t field g hc.prime hn hc.size hm hs
      (actionTables h main z M b v w t field g hc hn hm hs a)
      (sourceWord h main z M b v w t field g hc hn hv)
      (targetWord h main z M b v w t field g hc hn hw))

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
