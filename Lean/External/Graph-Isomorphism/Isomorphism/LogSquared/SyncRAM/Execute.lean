module

public import Isomorphism.LogSquared.SyncRAM.Positive

@[expose] public section

/-! # Decode the projection bit and call only the selected continuation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Joint
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Bound GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.LogSquared.Feedback
open GI.Quartic.Large.Linear
open GI.LogSquared.Wide.Focused Track VectorEntry.Carrier
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
variable {e : ℕ}
set_option maxRecDepth 3200
set_option maxHeartbeats 850000

open GI.Abelian.Preliminary GI.Abelian.Preliminary.Cover GI.Service GI.Height
open GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.ShortRead.Pullback
open VectorEntry
open Jobs.ChartRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {main : GI.CFSG} {x : α → Host e} {v : ∀ i, Visit (x i) main}

namespace Known
variable (u : Known Γ v)
include u
variable (b : ∀ i, Budget (x i)) (l : α → Script)
    (r : ∀ i, (v i).a.parent.frame.Raw)
    (ok : ∀ i, (v i).Accepted (b i) (l i) (r i) (v i).projected)
include ok

theorem suffix (hw : Word Γ (fun i => (v i).frontWord)) :
    Plays Γ l (fun i => (v i).response (r i)) := by
  have hb := emptyBit (z := fun i => (v i).projected)
    (fun i => GI.RAM.ShortRead.Pullback.reply (v i).q.Top.subtype) hw (fun _ => rfl) (fun _ _ => rfl)
  apply Plays.option hb
  · intro β f he
    have stop : ∀ i, l (f i) = [] ∧ r (f i) = none := by
      intro i
      have hv := ok (f i)
      rw [he i] at hv
      exact hv
    refine (Plays.done (Word.bit _ false)).congr (fun i => (stop i).1.symm) ?_
    intro i
    rw [(stop i).2]
    rfl
  intro β f c he
  have hc : Word (Γ.reindex f) (fun i => coset (v (f i)).q.Top.subtype (c i)) := by
    apply ((hw.reindex f).drop (Num.const _ 1)).congr
    intro i
    dsimp only [Function.comp_apply,Visit.frontWord]
    rw [he i]
    rfl
  exact (u.reindex f).positive (fun i => b (f i)) (fun i => l (f i))
    (fun i => r (f i)) (fun i => ok (f i)) c he hc

theorem execute :
    Plays Γ (fun i => (v i).frontLog ++ l i) (fun i => (v i).response (r i)) := by
  apply Plays.bind u.first (r := l)
  intro β f hw
  exact (u.reindex f).suffix (fun i => b (f i)) (fun i => l (f i))
    (fun i => r (f i)) (fun i => ok (f i)) hw

end Known

end GI.LogSquared.Wide.Wire.Payload.Joint
end
