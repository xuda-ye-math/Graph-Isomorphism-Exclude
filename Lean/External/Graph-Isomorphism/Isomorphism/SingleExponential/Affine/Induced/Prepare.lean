module

public import Isomorphism.Quartic.Affine.Induced.Prepare
public import Isomorphism.SingleExponential.Affine.Induced.Matrix
public import GIMachine.SingleExponential.Affine.Letters.Scale
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Induced.Padding

@[expose] public section

/-!
# Preparing the short question from the ordered grid
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common GI.RAM.QuarticProjection.Inflation

variable {α : Type} {Γ : Context α} {a i : ℕ}

namespace FinalData

variable {z : α → Principal.Final a i}

theorem singleExponentialKnown (A : Frame.Images) (solve : Merged.VisibleAt A (fun n => 2^n)) (h : FinalData Γ z)
    (hw : Num Γ (fun t => GI.SingleExponential.workScale (z t).d)) :
    Known Γ (fun t => request A (z t)) := by
  let v := fun t => (z t).view
  have hb := Cap.fixed_power (visible_capacity_singleExponential i hw h.scale) (Letters.singleExponentialPower a i)
  have limits := fun t => Letters.singleExponentialLimits (z t).C (z t).hd (z t).h
  exact ⟨h.parent.degree,h.chain.width h.parent v,h.parent.perms,actions h.parent v h.chain,
    singleExponentialAllowed A solve h.parent v h.chain (fun t => (z t).v) (fun t => (z t).w)
      h.source h.target hb (fun t => (limits t).2) (fun t => (limits t).1)⟩

end FinalData
end GI.RAM.First.Quartic.Inflation.Affine.Induced
