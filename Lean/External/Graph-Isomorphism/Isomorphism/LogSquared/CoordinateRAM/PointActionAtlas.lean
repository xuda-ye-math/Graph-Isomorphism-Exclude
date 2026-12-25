module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionPacket

@[expose] public section

/-! # Read the ambient operator and the basis directly from the atlas -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed GI.LogSquared.Models
open GI.LogSquared.Positions.Mixed.Chart
variable {G X ι : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
    [DecidableEq ι] [Fintype ι] {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ}
    (D : Atlas A w u p) {r : ℕ} (h : LinearLayout A w u r p)
    [Fact p.Prime] {F V : Type} [Field F] [Finite F] [Algebra (ZMod p) F]
    [AddCommGroup V] [Module F V] (M : LineModel A F V) {n : ℕ}
    (b : Basis (Fin n) F V) [DecidableEq F]
    (main : CFSG) (c : CoverFacts) (f : PolarFacts) (s : List A.ambient) (v z : V)
    {e : ℕ} (field : Basis (Fin e) (ZMod p) F)


def atlasPacket (D : Atlas A w u p) (M : LineModel A F V) (s : List A.ambient)
    (b : Basis (Fin n) F V) (field : Basis (Fin e) (ZMod p) F) : StackRead.Packet :=
  ⟨PointBoard.ofAtlas D s,V,JobTape.restrictedRow field b,Tape.evaluate D s M⟩

theorem atlasSetup_packet :
    let _ := atlasTypes D s
    (atlasSetup D h M b main c f s v z field).packet = atlasPacket D M s b field := by
  rfl

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
