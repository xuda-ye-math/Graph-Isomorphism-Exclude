module

public import Isomorphism.LogSquared.CoordinateRAM.StageAction
public import GIReduce.LogSquared.Coordinates.PlaneIndex

@[expose] public section

/-! # Expose the head planes and fourth plane in their original ambient coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

namespace PolarPlay

open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Wire.ModelPlay
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.Orthogonal QuadraticMap Module

open GI.LogSquared.Coordinates.Native.PlaneScan
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

variable {B : α → Format} {m : α → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (B i).K}
    {S : ∀ i, Stage (A i)}

variable (s : Space Γ B m) (a : Grid Γ B m A)
    (w : Word Γ (fun i => stageWord (S i))) (hd : ∀ i, 20 ≤ (S i).dim)
include s a w

theorem readPlane (hm : ∀ i, 3 ≤ (S i).dim) :
    PlaneRows Γ B m (fun i => (S i).embed) (fun i => (S i).plane (hm i)) :=
  (displayStage (S := S) s a w).pick (fun i => (S i).regular) hm

theorem readOne : Word Γ (fun i => stageWord ((S i).one (hd i))) :=
  stepStage (S := S) s a w (fun i => le_trans (by decide : 3 ≤ 20) (hd i))

theorem readTwo : Word Γ (fun i => stageWord ((S i).two (hd i))) :=
  stepStage (S := fun i => (S i).one (hd i)) s a (readOne (S := S) s a w hd)
    (fun i => le_trans (by decide : 3 ≤ 18) ((S i).one_bound (hd i)))

theorem readThree : Word Γ (fun i => stageWord ((S i).three (hd i))) :=
  stepStage (S := fun i => (S i).two (hd i)) s a (readTwo (S := S) s a w hd)
    (fun i => le_trans (by decide : 3 ≤ 16) ((S i).two_bound (hd i)))

theorem readLeft : PlaneRows Γ B m (fun i => (S i).embed)
    (fun i => ((S i).frame (hd i)).x) :=
  readPlane (S := S) s a w (fun i => le_trans (by decide : 3 ≤ 20) (hd i))

theorem readRight : Line Γ B m (fun i => (S i).embed ((S i).frame (hd i)).y.u) :=
  (readPlane (S := fun i => (S i).one (hd i)) s a (readOne (S := S) s a w hd)
    (fun i => le_trans (by decide : 3 ≤ 18) ((S i).one_bound (hd i)))).left

theorem readFourth : PlaneRows Γ B m (fun i => ((S i).three (hd i)).embed)
    (fun i => (S i).fourth (hd i)) :=
  readPlane (S := fun i => (S i).three (hd i)) s a (readThree (S := S) s a w hd)
    (fun i => le_trans (by decide : 3 ≤ 14) ((S i).three_bound (hd i)))

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
