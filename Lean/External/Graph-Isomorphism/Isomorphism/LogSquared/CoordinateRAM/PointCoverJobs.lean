module

public import Isomorphism.LogSquared.CoordinateRAM.PointBlockJobs

@[expose] public section

/-! # Compute covering products from the chart data and cut rows -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

namespace JobTape

open PositionTape

theorem blockLaws {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val)) :
    Branch.BlockLaws Γ (fun i => branch (y i) (r i)) := by
  intro x hx j k m hj hk hm
  let a := fun i => baseSlot (y i) (r i) (x i)
  let P := fun i => compress (y i).D (a i)
  apply cases_word (P := P) (compression (layers h) a hx)
  · let f := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
    choose z eq using fun i : Subtype P =>
      (branch (y (f i)) (r (f i))).compressed (x (f i)) i.property
    obtain ⟨q,hq,hv⟩ := hx.weaken inc
    have hz : Spectral.At (Γ.reindex f) (fun i => (y (f i)).D.activeRows)
        (fun i => (z i).val.val) := by
      refine ⟨q,hq,fun i => (hv i).trans ?_⟩
      exact congrArg (branch (y (f i)) (r (f i))).origin (eq i)
    have t := lightLaw (h.pull f inc) (fun i => r (f i)) (hr.weaken inc) z hz
      (hj.weaken inc) (hk.weaken inc) (hm.weaken inc)
    apply Num.congr t
    intro i
    have q := congrArg (fun b => bit ((branch (y (f i)) (r (f i))).localLaw b
      (j (f i)) (k (f i)) (m (f i)))) (eq i).symm
    with_reducible_and_instances exact q
  · let f := @Subtype.val α (fun i => ¬P i)
    have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
    exact plainLaw (h.pull f inc) (fun i => r (f i)) (fun i => x (f i))
      (hx.weaken inc) (fun i => i.property) (hj.weaken inc) (hk.weaken inc) (hm.weaken inc)

theorem covering : ReadsCover := by
  intro α Γ y h _ r hr g
  apply PointBoard.Laws.mul
  with_reducible_and_instances
    refine Branch.coverLaws (b := fun i => branch (y i) (r i)) (fun i => (y i).act)
      (selected h r hr) ?_ ?_
    · intro β Δ e inc
      exact navigate (h.pull e inc) (fun i => r (e i)) (hr.weaken inc) (pullCut r g inc)
    · intro β Δ e inc
      exact blockLaws (h.pull e inc) (fun i => r (e i)) (hr.weaken inc)

theorem renderAnswer (a : ReadsLifted) : JobTape.ReadsObserved := renderLifted covering a

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
