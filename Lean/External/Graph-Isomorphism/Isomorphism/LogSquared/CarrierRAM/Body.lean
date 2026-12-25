module

public import Isomorphism.LogSquared.CarrierRAM.Code
public import Isomorphism.LogSquared.CarrierRAM.Capacity
public import Isomorphism.LogSquared.LocalRAM.Query

@[expose] public section

/-! # Recording the actual expansion at one auxiliary node -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.Carrier
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open Track
variable {d e : ℕ} {j : Internal d} {R : Frame j}

open GI.Quartic.Large.Linear GI.Quartic.OrdinaryRAM
open Jobs.Visible.Limits
open GI.RAM GI.RAM.Formula


open GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers
variable {hd : 5 ≤ d} {w u work calls : ℕ} {c : Rules}

abbrev arena (R : Frame j) (e : ℕ) (hd : 5 ≤ d) :=
  Track.family R e (jobs R e hd)

variable (W : GI.Quartic.OrdinaryRAM.Wire (arena R e hd)
      (reply (F := R) (c := c) (w := w) (u := u)))
    (P : (arena R e hd).Program (reply (F := R) (c := c) (w := w) (u := u)))
    (f : Inputs R c w u) (C : Code) (z : (jobs R e hd).Job)

def Report (act : Wide.Action (P.recall (.inr z)) work calls) : Prop :=
  let p := atJob z
  ∃ s, Local.Capture W P f (.inr z) act.body (act.visits f) s ∧
    C p.kind p.word s (p.output (act.body.run f))

theorem emit (act : Wide.Action (P.recall (.inr z)) work calls)
    (body : P.expand (.inr z) (P.recall (.inr z)) = act.body)
    (visits : P.visits (.inr z) (P.recall (.inr z)) f = act.visits f)
    (out : W.output (.inr z) = (envelope R e hd).output z)
    (ok : Report W P f C z act) :
    ∃ s, Local.Record W P f (.inr z) (P.trace (.inr z) f) ((P.execute (.inr z)).requests f) s ∧
      C.total ((envelope R e hd).input z) s (W.result P f (.inr z)) := by
  obtain ⟨s,log,run⟩ := ok
  refine ⟨s,?_,?_⟩
  · unfold Branch.Program.trace
    erw [P.unfold_execute (.inr z),body,visits]
    exact log
  rw [Code.dispatches]
  unfold GI.Quartic.OrdinaryRAM.Wire.result
  erw [P.unfold_execute (.inr z),body,out,output_eq]
  exact run

end GI.LogSquared.Wide.VectorEntry.Carrier
end
