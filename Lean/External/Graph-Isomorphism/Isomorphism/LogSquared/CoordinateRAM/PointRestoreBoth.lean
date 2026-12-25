module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreAccess

@[expose] public section

/-! # Produce both expanded rank-one arrays in the request basis -/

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

theorem callRows (u : ∀ i, V i) (hu : ValueAccess field b Γ u)
    (y : ∀ i, List (End (F i) (V i)))
    (ey : ∀ i, y i = (List.finRange (n i)).map (rankOne (b i) (u i))) :
    Word Γ (fun i => (jobs h main z M b v w t field g i).rows
      (expandRows (V := End (F i) (V i)) (GI.FiniteAlgebra.Coordinates.readBasis (field i)).gens (y i))) := by
  let : ∀ i, Module (ZMod (x i).p) (End (F i) (V i)) :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (F i))
  let : ∀ i, IsScalarTower (ZMod (x i).p) (F i) (End (F i) (V i)) :=
    fun _ => IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let B := fun i => unitsBasis (b i)
  let S := fun i => rankOne (b i) (u i)
  have r : Coefficients field B Γ S := digits field B hc S (unitRows field b hc hn u hu)
  apply (rowWord field B hn (hn.mul hn) hc.size S r).congr
  intro i
  rw [ey]
  rfl

theorem sourceWord (hu : ValueAccess field b Γ v) :
    Word Γ (fun i => (jobs h main z M b v w t field g i).rows
      (jobs h main z M b v w t field g i).request.rs) :=
  callRows h main z M b v w t field g hc hn v hu
    (fun i => (request (x i) (h i) (main i) (z i) (M i) (b i) (v i) (w i) (t i) (g i)).source)
    (fun i => requestSource (x i) (h i) (main i) (z i) (M i) (b i) (v i) (w i) (t i) (g i))

theorem targetWord
    (hu : ValueAccess field b Γ (fun i => destination (x i) (z i) (M i) (w i) (t i) (g i))) :
    Word Γ (fun i => (jobs h main z M b v w t field g i).rows
      (jobs h main z M b v w t field g i).request.ts) :=
  callRows h main z M b v w t field g hc hn
    (fun i => destination (x i) (z i) (M i) (w i) (t i) (g i)) hu
    (fun i => (request (x i) (h i) (main i) (z i) (M i) (b i) (v i) (w i) (t i) (g i)).target)
    (fun i => requestTarget (x i) (h i) (main i) (z i) (M i) (b i) (v i) (w i) (t i) (g i))

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
