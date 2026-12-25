module

public import Isomorphism.LogSquared.SyncRAM.Dialogue
public import Isomorphism.LogSquared.SyncRAM.Simple
public import Isomorphism.LogSquared.SyncRAM.Evidence

@[expose] public section

/-! # Branch on the actual empty and selected bits of the reconstructed chart -/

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

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

theorem cases_play {x : α → Host e} (main : GI.CFSG) (y : ∀ i, Scene (x i))
    (b : ∀ i, Budget (x i)) (d : Host.Shown Γ x)
    (h : Jobs.AttachRAM.Trial.Input Γ (fun i => (y i).x))
    (l : α → Script) (z : ∀ i, (y i).result)
    (ok : ∀ i, (y i).Certificate main (b i) (l i) (z i)) :
    Plays Γ l (fun i => GI.RAM.ShortRead.Pullback.reply (y i).H.subtype (z i)) := by
  apply Plays.ifTest h.blank
  · intro β f hb
    exact Basic.play_empty (h.reindex f) (d.scale.reindex f) hb (fun i => l (f i))
      (fun i => z (f i)) (fun i => (y (f i)).empty_case main (b (f i)) (ok (f i)) (hb i))
  intro β f hn
  have h₁ := (h.reindex f).given hn
  apply Plays.ifTest h₁.selected
  · intro γ g hs
    let u := fun i => (y (f (g i))).select main (b (f (g i))) (hn (g i)) (hs i)
    choose s hl hz using fun i =>
      (y (f (g i))).large_case main (b (f (g i))) (ok (f (g i))) (hn (g i)) (hs i)
    have run : Running ((Γ.reindex f).reindex g) u :=
      ⟨(d.reindex f).reindex g,h₁.reindex g⟩
    exact (run.run s).congr (fun i => (hl i).symm)
      (fun i => congrArg (GI.RAM.ShortRead.Pullback.reply (y (f (g i))).H.subtype) (hz i).symm)
  intro γ g hs
  exact Basic.play_direct ((h.reindex f).reindex g) ((d.scale.reindex f).reindex g)
    (fun i => hn (g i)) (fun i => l (f (g i))) (fun i => z (f (g i)))
    (fun i => (y (f (g i))).direct_case main (b (f (g i))) (ok (f (g i))) (hn (g i)) (hs i))

end GI.LogSquared.Wide.Wire.Payload.Joint
end
