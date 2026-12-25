module

public import Isomorphism.LogSquared.FrameRAM.Node

@[expose] public section

/-! # A computable coefficient image representing a cyclic space without rank inflation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
namespace Column
variable {F A V : Type} [Field F] [Ring A] [Algebra F A] [AddCommGroup V]
    [Module F V] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V] {m : ℕ}
    (b : Basis (Fin m) F A)

def operator (V : Type) [AddCommGroup V] [Module F V] [Module Aᵐᵒᵖ V]
    [IsScalarTower F Aᵐᵒᵖ V] (i : Fin m) : Module.End F V :=
  Algebra.lsmul F F V (MulOpposite.op (b i))

def slice (i : Fin m) (x : V) : Submodule F V :=
  (rowSpan F (cyclicRows b x)).map (operator b V i)

/-- A promise about the actual coefficient basis. Every matrix unit works,
so the machine can use the first column without any change of coordinates. -/
structure Thin (V : Type) [AddCommGroup V] [Module F V] [Module Aᵐᵒᵖ V]
    [IsScalarTower F Aᵐᵒᵖ V] : Prop where
  reflects : ∀ (i : Fin m) (x y : V), slice b i x = slice b i y →
    rowSpan F (cyclicRows b x) = rowSpan F (cyclicRows b y)
  size : ∀ (i : Fin m) (x : V), finrank F (slice b i x) *
    finrank F (LinearMap.range (operator b V i)) ≤ finrank F V

end Column

abbrev Thin (v : Node) := Column.Thin v.B.coeff v.V

end Node

end GI.LogSquared.FrameRAM
end
