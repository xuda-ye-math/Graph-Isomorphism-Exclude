module

public import Isomorphism.LogSquared.CoordinateRAM.PointSpanServices

@[expose] public section

/-! # Transport the installed product work to an atlas presentation -/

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

def atlasWork :
    let _ := atlasTypes D s
    PointBoard.BranchPlan.ProductWork (atlasStore D h M b main c f s v z field) := by
  let _ := atlasTypes D s
  let _ : Fact (PointBoard.ofAtlas D s).p.Prime := inferInstanceAs (Fact p.Prime)
  let _ : Algebra (ZMod (PointBoard.ofAtlas D s).p) F := inferInstanceAs (Algebra (ZMod p) F)
  exact (PointBoard.ofAtlas D s).installedWork M h main b v z c f field

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
