module

public import Isomorphism.LogSquared.ProjectedRAM.Comparison

@[expose] public section

/-! # Computing a comparison from the two visible vector words -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ProjectedPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Ordinary GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.Bound GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.Quartic


namespace PairData
variable {z : α → PairStage} (h : PairData Γ z)
include h

open Affine.Induced

theorem compare (a b : ∀ i, (z i).N.V)
    (ha : Word Γ (fun i => (z i).row (a i))) (hb : Word Γ (fun i => (z i).row (b i))) :
    Plays Γ (fun i => (z i).port.log ((z i).compare (a i) (b i)))
      (fun i => (z i).reply ((z i).port.output ((z i).compare (a i) (b i))).data) := by
  let P := fun i => (z i).zero (a i) (b i)
  apply Plays.cases (P := P) (anyZero (M := fun i => (z i).N) a b ha hb)
  · let f := @Subtype.val α P
    have done := shortReply (h.data.reindex f) (fun i => (z (f i)).view)
      (fun i => a (f i)) (fun i => b (f i)) (ha.reindex f) (hb.reindex f)
    apply (Plays.done done).congr
    · exact fun i => ((z (f i)).singular_out _ _ i.property).1.symm
    exact fun i => congrArg (z (f i)).reply ((z (f i)).singular_out _ _ i.property).2.symm
  let f := @Subtype.val α (fun i => ¬ P i)
  have k := h.pairs (Δ := Γ.reindex f) f ⟨id,fun _ _ => rfl⟩
    (fun i => (z (f i)).request (a (f i)) (b (f i)) i.property) (ha.reindex f) (hb.reindex f)
  exact k.congr (fun i => (z (f i)).regular_log _ _ i.property)
    (fun i => congrArg (z (f i)).reply
      ((z (f i)).regular_out _ _ i.property (h.valid (f i))))

end PairData

theorem Visible.stage {z : α → Route} (h : Visible Γ z) :
    PairData Γ (fun i => (z i).stage) := ⟨h.data,h.valid,h.pairs⟩


namespace Visible
variable {z : α → Route} (h : Visible Γ z)
include h

theorem compare (a b : ∀ i, (z i).N.V)
    (ha : Word Γ (fun i => (z i).row (a i))) (hb : Word Γ (fun i => (z i).row (b i))) :
    Plays Γ (fun i => (z i).port.log ((z i).compare (a i) (b i)))
      (fun i => (z i).reply ((z i).port.output ((z i).compare (a i) (b i))).data) :=
  h.stage.compare a b ha hb

end Visible

end GI.LogSquared.Wide.Wire.ProjectedPlay
end
