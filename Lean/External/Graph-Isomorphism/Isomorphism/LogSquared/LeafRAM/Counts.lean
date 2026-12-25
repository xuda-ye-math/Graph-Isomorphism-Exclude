module

public import Isomorphism.LogSquared.LeafRAM.Finish
public import Isomorphism.LogSquared.LeafRAM.Scale

@[expose] public section

/-! # Bounding adaptive intersections, including empty tables -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}
variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame
open GI.LogSquared.Feedback

namespace Session

variable (x : Session k)

theorem domain_le : x.t.x.s ≤ x.t.work main c pol :=
  (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

theorem measure_le : x.n main c pol ≤ (x.t.work main c pol + 2)^1 := by
  rw [pow_one]
  exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

theorem count (k : ℕ) :
    Paid (fun x : Session k => x.t.work main c pol) (fun x => x.t.x.d)
      (fun x => (x.log main c pol).length) := by
  let r := Matching.rates.localPrice.calls
  refine ⟨r.param,1*r.size,fun y => ?_⟩
  dsimp only
  rw [log,List.length_map]
  have h := Matching.solve_price y.t.hint main y.t.hd (Nat.le_add_right _ _)
    (y.t.visible main c pol) y.f
  exact h.2.1.trans (Matching.rate r y.t.x.d (y.measure_le main c pol))

theorem shape (j : Internal x.t.x.d) (h : j ∈ (x.t.play main c pol).requests x.f) :
    Matching.Reached x.t.x.d x.t.x.s j ∧
    x.t.x.d+j.measure ≤ (x.t.work main c pol+2)^11 := by
  have hit := Matching.solve_shape x.t.hint main x.t.hd (Nat.le_add_right _ _)
    (x.t.visible main c pol) x.f j h
  exact ⟨hit,Whole.packet (x.domain_le main c pol)
    (x.t.degree_le.trans (x.t.before_le main c pol)) hit⟩

theorem questions (z : Bits × Bits) (hz : z ∈ x.log main c pol) :
    z.1.length ≤ (x.t.work main c pol+2)^11 := by
  unfold log at hz
  obtain ⟨j,h,rfl⟩ := List.mem_map.mp hz
  apply le_trans _ (x.shape main c pol j h).2
  exact (Nat.le_add_left _ 16).trans (Nat.le_add_left _ x.t.x.d)

end Session

end GI.LogSquared.Wide.Wire.LeafPlay
end
