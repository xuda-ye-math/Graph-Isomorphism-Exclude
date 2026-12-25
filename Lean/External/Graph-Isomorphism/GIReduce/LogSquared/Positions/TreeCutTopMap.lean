module

public import GIReduce.LogSquared.Positions.TreeCutTopComponent

@[expose] public section

/-!
# The projected origin and the radical kernel in prime coordinates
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
    {J : Type}
variable (b : J → BlockForm p G) (D : ChartData M b) [DecidableEq J]
variable (w : bandFibre M)

def formMap : BandMap M (fromForm M b D w) := by
  let _ : ∀ i, Module (ZMod p) (RowsOf (b i)) := fun i => rowModule (b i)
  let _ : Module (ZMod p) (bandImage M) :=
    Module.compHom (bandImage M) (algebraMap (ZMod p) F)
  let _ : Module (ZMod p) M.band := Module.compHom M.band (algebraMap (ZMod p) F)
  let _ : ∀ i, Module (ZMod p) (arrayOf (fromForm M b D w i)) :=
    fun i => primeModule (fromForm M b D w i)
  refine {
    linear := {
      toFun := fun v => D.E (bandProjection M v)
      map_add' := fun x y => by rw [map_add,map_add]; rfl
      map_smul' := ?_ }
    onto := D.E.surjective.comp (band_projection_onto M)
    kernel := ?_
    shift := D.E (D.o.project M.point) }
  · intro a v
    have he : bandProjection M (a • v) = a • bandProjection M v :=
      map_smul ((bandProjection M).restrictScalars F) (algebraMap (ZMod p) F a) v
    rw [he]
    exact map_smul D.E a _
  intro v
  change D.E (bandProjection M v) = 0 ↔ _
  rw [map_eq_zero_iff D.E D.E.injective,band_projection_kernel]

theorem form_read (v : bandFibre M) (i : J) :
    bandRead M (fromForm M b D w) (formMap M b D w) v i =
      readFactor M D.o (rowAt M b D) i v := by
  let _ : ∀ i, Module (ZMod p) (RowsOf (b i)) := fun i => rowModule (b i)
  let _ : Module (ZMod p) (bandImage M) :=
    Module.compHom (bandImage M) (algebraMap (ZMod p) F)
  change (D.E (bandProjection M (deviation M v)) + D.E (D.o.project M.point)) i =
    D.E (D.o.project v.val) i
  rw [← map_add,← D.o.onBand]
  change D.E (D.o.project (v.val - M.point) + D.o.project M.point) i = _
  rw [map_sub,sub_add_cancel]

end Cut

end Mixed
end GI.LogSquared.Positions
end

