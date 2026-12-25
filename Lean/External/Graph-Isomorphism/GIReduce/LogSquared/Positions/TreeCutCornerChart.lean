module

public import GIReduce.LogSquared.Positions.TreeCutCornerPrime

@[expose] public section

/-!
# Matrix coordinates of the band and their prime linearity from a ring chart
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport Blocks.Sections MulOpposite
variable {C F G : Type} [Ring C] [Field F] [Group G] [Algebra F C] [Module.Finite F C]
    (M : Layer Cᵐᵒᵖ F G)
variable [Finite F] [Finite G]
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
variable (c : RingChart F (allowed M)) (s : ∀ i, Pivot (c.b i))
    [Module (frameRing c.b) (bandImage M)]
    (he : ∀ (a : Cᵐᵒᵖ) (v : bandImage M), (c.π a : frameRing c.b) • v = a • v)
    (o : Origin M) (l : OriginLift M o) (σ : G → correctedGroup M)
    (hσ : Function.RightInverse σ (forgetCorrection M))
    (r : ∀ i, RowRule c.b s i (bandImage M) G)
    (rep : ∀ i v g, allParts c.b s (bandImage M)
      (topRead M o ((correctedAction M).act v (σ g))) i =
      rowFormula c.b s i (bandImage M) (r i) (allParts c.b s (bandImage M) (topRead M o v) i) g)

def chartOfRules [Finite (bandImage M)] :
    ChartData M (forms c.b s (bandImage M) p r) where
  π := c.π
  onto := c.onto
  rad := c.kernel.le
  corner := c.corner
  o := o
  l := l
  σ := σ
  hσ := hσ
  E := by
    letI : Module (ZMod p) (bandImage M) :=
      Module.compHom (bandImage M) (algebraMap (ZMod p) F)
    exact primeParts c.b s (bandImage M) p r
  mul := by
    intro i a v
    change allParts c.b s (bandImage M) (a • v) i =
      columnEffect (c.π a i) (allParts c.b s (bandImage M) v i)
    rw [← he]
    exact parts_mul c.b s i (bandImage M) (c.π a) v
  rep := rep

end Cut

end Mixed
end GI.LogSquared.Positions
end

