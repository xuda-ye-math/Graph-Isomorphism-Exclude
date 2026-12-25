module

public import Isomorphism.LogSquared.SyncRAM.Cases
public import Isomorphism.LogSquared.SyncRAM.Suffix

@[expose] public section

/-! # A successful projection determines the normalized chart and its final reply -/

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

variable {h : Host e} {main : GI.CFSG}
namespace Visit
variable (v : Visit h main)

theorem fits (c : GeneratorCoset v.q.Top) (he : v.projected = some c) : v.q.MatchesCoset c := by
  have hv := v.correct
  rw [he] at hv
  exact (show c.solutions = _ from hv).le

end Visit

variable {main : GI.CFSG} {x : α → Host e} {v : ∀ i, Visit (x i) main}

namespace Known
variable (u : Known Γ v)
include u
variable (b : ∀ i, Budget (x i)) (l : α → Script)
    (r : ∀ i, (v i).a.parent.frame.Raw)
    (ok : ∀ i, (v i).Accepted (b i) (l i) (r i) (v i).projected)
include ok

set_option maxHeartbeats 1500000 in
theorem positive (c : ∀ i, GeneratorCoset (v i).q.Top)
    (eq : ∀ i, (v i).projected = some (c i))
    (hc : Word Γ (fun i => coset (v i).q.Top.subtype (c i))) :
    Plays Γ l (fun i => (v i).response (r i)) := by
  let _ := GI.LogSquared.CoreRAM.Clock.short main
  let y := fun i => (v i).scene (c i)
  have accepted : ∀ i, ∃ z, (y i).Certificate main (b i) (l i) z ∧
      r i = (v i).q.reply (v i).gate (c i) z := by
    intro i
    have hv := ok i
    rw [eq i] at hv
    exact hv
  choose z cert out using accepted
  have fit := fun i => (v i).fits (c i) (eq i)
  have inputs : Jobs.AttachRAM.Trial.Input Γ (fun i => (y i).x) :=
    ⟨u.display.degree,u.display.scale,u.data.chartData (fun i => (v i).gate) c fit hc⟩
  have run := cases_play main y b u.display inputs l z cert
  apply Plays.finish run
  intro β f recv
  apply ((u.reindex f).data.reply (fun i => (v (f i)).gate) (fun i => c (f i))
    (fun i => fit (f i)) (hc.reindex f) (fun i => z (f i)) recv).congr
  exact fun i => congrArg (v (f i)).response (out (f i)).symm

end Known

end GI.LogSquared.Wide.Wire.Payload.Joint
end
