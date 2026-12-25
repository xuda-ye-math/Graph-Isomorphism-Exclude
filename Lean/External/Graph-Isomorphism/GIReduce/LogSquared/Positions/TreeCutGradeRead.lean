module

public import GIReduce.LogSquared.Positions.TreeCutGradeTranslations

@[expose] public section

/-!
# Affine coordinates with radical kernel supply both the price and translation lifting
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
    {J : Type} (b : J → Component p G)

structure BandMap where
  linear :
    letI : ∀ i, Module (ZMod p) (arrayOf (b i)) := fun i => primeModule (b i)
    letI : Module (ZMod p) M.band := Module.compHom M.band (algebraMap (ZMod p) F)
    M.band →ₗ[ZMod p] (∀ i, arrayOf (b i))
  onto : Function.Surjective linear
  kernel : ∀ v : M.band, linear v = 0 ↔ v.val ∈ Blocks.Sections.cut M.band
  shift : ∀ i, arrayOf (b i)

def deviation (v : bandFibre M) : M.band := ⟨v.val - M.point,v.property⟩

variable (D : BandMap M b)

def bandRead (v : bandFibre M) := D.linear (deviation M v) + D.shift

omit [Finite F] [Finite G] [Module.Finite F C] in
theorem read_iff (v w : bandFibre M) :
    bandRead M b D v = bandRead M b D w ↔ w.val - v.val ∈ Blocks.Sections.cut M.band := by
  let _ : ∀ i, Module (ZMod p) (arrayOf (b i)) := fun i => primeModule (b i)
  let _ : Module (ZMod p) M.band := Module.compHom M.band (algebraMap (ZMod p) F)
  rw [bandRead,bandRead,add_left_inj,eq_comm,← sub_eq_zero,← map_sub,D.kernel]
  change (w.val - M.point) - (v.val - M.point) ∈ Blocks.Sections.cut M.band ↔ _
  rw [sub_sub_sub_cancel_right]

theorem band_restore (v w : bandFibre M) (h : bandRead M b D v = bandRead M b D w) :
    ∃ k ∈ (forgetCorrection M).ker, (correctedAction M).act v k = w :=
  restore_translation M v w ((read_iff M b D v w).mp h)

end Cut

end Mixed
end GI.LogSquared.Positions
end

