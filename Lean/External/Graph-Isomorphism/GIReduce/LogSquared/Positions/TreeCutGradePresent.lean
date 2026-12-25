module

public import GIReduce.LogSquared.Positions.TreeCutGradeRead

@[expose] public section

/-!
# A grade constructor from equivariant coordinates and single-block lifts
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
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] {J : Type}
    (b : J → Component p G) (r : List J) (hr : ∀ i, i ∈ r)
    (T : ∀ i, RightAction (correctedGroup M) (arrayOf (b i)))
    (hi : Isolates (forgetCorrection M) b T)
    (σ : G → correctedGroup M) (hσ : Function.RightInverse σ (forgetCorrection M))
    (rep : ∀ i m g, (T i).act m (σ g) = rawMove (b i).A (b i).u (b i).a (b i).d m g)
    (kernel : ∀ i m n, n ∈ pureOrbit m ↔ ∃ h ∈ (forgetCorrection M).ker, (T i).act m h = n)
    (D : BandMap M b)
    (equiv : ∀ v h i, bandRead M b D ((correctedAction M).act v h) i = (T i).act (bandRead M b D v i) h)
    (w : bandFibre M) (hw : Submodule.span Cᵐᵒᵖ {w.val} = M.right)
    (hx : ∀ i, bandRead M b D (bandPoint M) i = (b i).m) (hy : ∀ i, bandRead M b D w i = (b i).n)

def presentedGrade [Fintype J] [DecidableEq J] (hn : r.Nodup) : Grade p M where
  J := J
  blocks := b
  order := r
  once := hn
  full := hr
  coordinates := D.linear
  onto := D.onto
  exactSet := grade_exact M b r hr T hi σ hσ rep kernel (bandRead M b D)
    equiv w hw hx hy (band_restore M b D)

end Cut

end Mixed
end GI.LogSquared.Positions
end

