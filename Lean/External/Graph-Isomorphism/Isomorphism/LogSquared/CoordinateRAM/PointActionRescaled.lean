module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionGrid
public import GIReduce.LogSquared.Coordinates.FrameScale

@[expose] public section

/-! # Rescale local frames without changing the encoded tensor result -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
namespace TensorEntry
variable {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}

open GI.LogSquared.Coordinates

def Grid.rescale {F : Type} [Field F] (z : Grid F) (a : z.X → Fˣ) : Grid F :=
  { z with M := FrameScale.motion z.M a }

theorem Grid.sameAction {F : Type} [Field F] (z : Grid F) (a : z.X → Fˣ) (v : z.space) :
    (z.rescale a).act v = z.act v :=
  FrameScale.exact_operator z.M a z.g v

theorem useScaled (z : ∀ i, Grid (K i)) (h : Nonunit.Visible Γ b)
    (hm : Num Γ (fun i => (z i).m)) (hs : Num Γ (fun i => (z i).l.length))
    (a : ∀ i, (z i).X → (K i)ˣ)
    (c : Inputs (fun i => (z i).rescale (a i)) Γ b) (v : ∀ i, (z i).space)
    (hv : Word Γ (fun i => JobTape.restrictedRow (b i) (z i).basis (v i))) :
    Word Γ (fun i => JobTape.restrictedRow (b i) (z i).basis ((z i).act (v i))) := by
  apply (useGrid (fun i => (z i).rescale (a i)) h hm hs c v hv).congr
  intro i
  exact congrArg (JobTape.restrictedRow (b i) (z i).basis) ((z i).sameAction (a i) (v i))

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
