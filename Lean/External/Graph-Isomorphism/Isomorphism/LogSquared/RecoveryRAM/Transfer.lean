module

public import Isomorphism.LogSquared.RecoveryRAM.Parallel

@[expose] public section

/-! # Changing the accounting of a vector service without reducing its program -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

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
open ProjectedPlay
open GI.RAM.First.Quartic.Inflation.Affine.Induced

open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

theorem transfer {b z : α → PairStage} (h : Runs Γ b)
    (f : ∀ i, (z i).N.VectorPair → (b i).N.VectorPair)
    (hs : ∀ i (q : (z i).N.VectorPair), (z i).row q.source = (b i).row (f i q).source)
    (ht : ∀ i (q : (z i).N.VectorPair), (z i).row q.target = (b i).row (f i q).target)
    (hl : ∀ i (q : (z i).N.VectorPair), (b i).port.log ((b i).B.run (f i q)) = (z i).port.log ((z i).B.run q))
    (ho : ∀ i (q : (z i).N.VectorPair), (b i).reply ((b i).port.output ((b i).B.run (f i q))) =
      (z i).reply ((z i).port.output ((z i).B.run q))) : Runs Γ z := by
  intro β Δ e inc q u v
  have k := h e inc (fun i => f (e i) (q i))
    (u.congr (fun i => hs (e i) (q i))) (v.congr (fun i => ht (e i) (q i)))
  exact k.congr (fun i => hl (e i) (q i)) (fun i => ho (e i) (q i))

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
