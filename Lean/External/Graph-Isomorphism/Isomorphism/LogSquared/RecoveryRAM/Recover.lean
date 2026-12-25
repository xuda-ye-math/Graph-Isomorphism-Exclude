module

public import Isomorphism.LogSquared.RecoveryRAM.Columns

@[expose] public section

/-! # Reducing the vector procedure to its last restricted nonzero calls -/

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


namespace Known
variable {b : α → Board} (h : Known Γ b)
include h

theorem play (q : ∀ i, (b i).N.VectorPair)
    (hs : Word Γ (fun i => (b i).parent.row (q i).source))
    (ht : Word Γ (fun i => (b i).parent.row (q i).target)) :
    Plays Γ (fun i => (b i).port.log ((b i).solve.run (q i)))
      (fun i => (b i).parent.reply ((b i).port.output ((b i).solve.run (q i)))) := by
  let last := fun i => (b i).last (q i) (h.valid i)
  have run := (h.grid q hs ht).bind (r := fun i => (b i).port.log (last i))
    (v := fun i => Solvable.reply (b i).T.action ((b i).port.output (last i))) (by
      intro β e hw
      have k := h.reindex e
      exact Marked.Data.head (p := fun i => (b (e i)).port) k.tables
        (fun i => (b (e i)).T) (fun i => (b (e i)).split) k.layout
        (fun i => (b (e i)).table (q (e i)) (h.valid (e i))) (fun i => last (e i))
        (fun i => h.seen (e i) _ ((b (e i)).bound (q (e i)) (h.valid (e i))))
        (k.packet (fun i => q (e i)) hw))
  exact run.congr (fun i => (b i).log_solve (q i) (h.valid i))
    (fun i => (b i).answer (q i) (h.valid i))

theorem runs : Runs Γ (fun i => (b i).parent) := by
  intro β Δ e inc q hs ht
  exact (h.pull e inc).play q hs ht

end Known

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
