module

public import Isomorphism.LogSquared.CoordinateRAM.PointSamePrime
public import Isomorphism.LogSquared.CoordinateRAM.PointNative

@[expose] public section

/-! # Keep the original atlas instances when packaging a scalar request -/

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

abbrev atlasTypes : Fintype (PointBoard.ofAtlas D s).I := inferInstanceAs (Fintype ι)

def atlasPlan : (PointBoard.ofAtlas D s).BranchPlan r := by
  let _ := atlasTypes D s
  let _ : Fact (PointBoard.ofAtlas D s).p.Prime := inferInstanceAs (Fact p.Prime)
  let _ : Algebra (ZMod (PointBoard.ofAtlas D s).p) F := inferInstanceAs (Algebra (ZMod p) F)
  exact (PointBoard.ofAtlas D s).installedPlan M h main b v z c f field

theorem atlas_answer :
    let _ := atlasTypes D s
    (samePrime D h M b main c f s v z field).answer =
      (atlasPlan D h M b main c f s v z field).result := by
  let _ := atlasTypes D s
  let _ : Fact (PointBoard.ofAtlas D s).p.Prime := inferInstanceAs (Fact p.Prime)
  let _ : Algebra (ZMod (PointBoard.ofAtlas D s).p) F := inferInstanceAs (Algebra (ZMod p) F)
  exact (PointBoard.ofAtlas D s).installed_plan M h main b v z c f field

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
