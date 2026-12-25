module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreBoth

@[expose] public section

/-! # Read a scalar-restricted conjugation table from the two action matrices -/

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
include hc hn

abbrev motionAt (i : α) (k : (selected (x i) (h i) (main i) (z i)).T) :=
  ((x i).D.context (M i)).action.act (inclusion (x i) (z i) k.val)

theorem imageAt (k : ∀ i, (selected (x i) (h i) (main i) (z i)).T)
    (a : ActionAccess field b Γ (fun i => motionAt h main z M i (k i)))
    (d : ActionAccess field b Γ (fun i => (motionAt h main z M i (k i)).symm)) :
    Word Γ (fun i => (jobs h main z M b v w t field g i).rows
      ((jobs h main z M b v w t field g i).images (k i))) := by
  let : ∀ i, Module (ZMod (x i).p) (End (F i) (V i)) :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (F i))
  let : ∀ i, IsScalarTower (ZMod (x i).p) (F i) (End (F i) (V i)) :=
    fun _ => IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let A := fun i => motionAt h main z M i (k i)
  let B := fun i => unitsBasis (b i)
  have r : NativeEntries field B Γ (fun i j => (A i).conj (B i j)) :=
    conjugateRows field b hc hn A a d
  exact imageWord field B (hn.mul hn) hc.size (fun i => (A i).conj.toLinearMap)
    (digits field B hc (fun i j => (A i).conj (B i j)) r)

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
