module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreInstalled

@[expose] public section

/-! # Return the exact encoded correction at a successful installed trial -/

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
    [∀ i, Finite (F i)] [∀ i, DecidableEq (F i)] [∀ i, Algebra (ZMod (x i).p) (F i)]
    {e n : α → ℕ} (M : ∀ i, LineModel (x i).A (F i) (V i))
    (b : ∀ i, Basis (Fin (n i)) (F i) (V i)) (v w : ∀ i, V i) (t : ∀ i, (x i).upper)
    (c : ∀ _ : α, CoverFacts) (f : ∀ _ : α, PolarFacts)
    (field : ∀ i, Basis (Fin (e i)) (ZMod (x i).p) (F i))

abbrev answersAt : Solvers h main z :=
  fun i => linearResult (x i) (h i) (main i) (z i) (M i) (b i) (v i) (w i) (t i) (field i)

theorem installedVisible (hm : Num Γ (fun i => (x i).points.length))
    (hz : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (z i)))
    (hl : Lists h main z Γ) (hs : Results h main z Γ (answersAt h main z M b v w t field)) :
    Word Γ (fun i => Solvable.reply (x i).stabilizerAction
      (((x i).installedPlan (M i) (h i) (main i) (b i) (v i) (w i) (c i) (f i) (field i)).correction
        (t i) (z i))) := by
  apply (visible h main z hm hz hl _ hs).congr
  intro i
  exact congrArg (Solvable.reply (x i).stabilizerAction)
    (installed (x i) (h i) (main i) (z i) (M i) (b i) (v i) (w i) (t i) (c i) (f i) (field i)).symm

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
