module

public import Isomorphism.Quartic.Affine.Induced.Prepare
public import GIMachine.Enumeration.Affine.Letters.Scale
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.Enumeration.Affine.Induced.Padding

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

theorem enumerationKnown (A : Frame.Images) (solve : Merged.Visible A) (h : FinalData Γ z)
    (hw : Num Γ (fun t => GI.Enumeration.workScale (z t).d)) :
    Known Γ (fun t => request A (z t)) := by
  let v := fun t => (z t).view
  have hb := Cap.fixed_power (visible_capacity_enumeration i hw h.scale) (Letters.exponent a i)
  have limits := fun t => Letters.enumerationLimits (z t).C (z t).hd (z t).h
  exact ⟨h.parent.degree,h.chain.width h.parent v,h.parent.perms,actions h.parent v h.chain,
    allowed A solve h.parent v h.chain (fun t => (z t).v) (fun t => (z t).w)
      h.source h.target hb (fun t => (limits t).2) (fun t => (limits t).1)⟩

end FinalData
end GI.RAM.First.Quartic.Inflation.Affine.Induced
