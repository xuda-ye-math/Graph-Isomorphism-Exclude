module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreCall

@[expose] public section

/-! # Run the expanded field transport and compress the answer on the original points -/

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

theorem answerWord
    (given : LinearRAM.Input Γ (fun i => call (x i) (h i) (main i) (z i) (M i) (b i) (v i) (w i) (t i) (field i) (g i))) :
    Word Γ (fun i => Solvable.reply (innerPerm (x i) (h i) (main i) (z i))
      (linearResult (x i) (h i) (main i) (z i) (M i) (b i) (v i) (w i) (t i) (field i) (g i))) := by
  let a := fun i => call (x i) (h i) (main i) (z i) (M i) (b i) (v i) (w i) (t i) (field i) (g i)
  let q := fun i => request (x i) (h i) (main i) (z i) (M i) (b i) (v i) (w i) (t i) (g i)
  have raw : Word Γ (fun i => (a i).reply) := LinearRAM.serves a given
  exact GI.RAM.QuarticProjection.Cyclic.shorten
    (fun i => (a i).act) (fun i => (a i).faithful)
    (fun i => Sift.fastMember (q i).faithful (q i).points)
    (fun i => Sift.fastMember_correct _ (q i).injective _ (q i).complete)
    (fun i => (a i).run.answer) given.toData.degree raw

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
