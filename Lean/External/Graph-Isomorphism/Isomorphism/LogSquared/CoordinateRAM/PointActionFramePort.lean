module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameScaled
public import GIReduce.LogSquared.Coordinates.FrameMoving

@[expose] public section

/-! # A based slot and its identification with a representative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module GI.LogSquared.Coordinates.FrameScale
open GI.RAM.First.Quartic.Inflation.Affine
namespace FramePlay
structure Port (F : Type) [Field F] (n : ℕ) where
  V : Type
  W : Type
  [a : AddCommGroup V]
  [b : Module F V]
  [c : AddCommGroup W]
  [d : Module F W]
  m : ℕ
  slot : Basis (Fin n) F V
  rep : Basis (Fin m) F W
  frame : V ≃ₗ[F] W

attribute [instance] Port.a Port.b Port.c Port.d

structure Passage (F : Type) [Field F] (l n : ℕ) where
  target : Port F l
  source : Port F n
  step : source.W ≃ₗ[F] target.W

variable {F : Type} [Field F] {l n : ℕ}

def Port.weight (v : Port F n) : Fˣ := firstWeight v.slot v.rep v.frame

def Passage.entry (v : Passage F l n) (r : Fin l) (s : Fin n) : F :=
  ((v.source.weight / v.target.weight : Fˣ) : F) *
    v.target.slot.repr (v.target.frame.symm
      (v.step (v.source.frame (v.source.slot s)))) r

end FramePlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
