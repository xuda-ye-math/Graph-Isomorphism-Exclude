module

public import Isomorphism.LogSquared.VectorRAM.Threshold

@[expose] public section

/-! # The prescribed terminal service transmits exactly the advertised answer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Motion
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


open VectorEntry
open Jobs.VectorRAM
open GI.LogSquared.CoreRAM (Packet)

open GI.Faithful.Ordinary.Frame.Quartic
variable {h : Host e} {H : Test e} {work calls budget : ℕ}
    (L : TerminalEntry.Large h.x.F e h.c h.w h.u work calls)

abbrev long (x : Leaf h) (hz : reps h x.v x.core = []) :=
  L x.v.frame x.v.problem x.core.1 x.core.2 x.v.bounded x.v.sourced x.v.roots x.v.reached
    ((Threshold.empty x.core.2.gens hz).trans_eq x.core.2.index_eq) x.v.pair

def PaidLarge (H : Test e) : Prop :=
  ∀ (x : Leaf h) (hz : reps h x.v x.core = []),
    H h x.v x.core (h.port.log (long L x hz).body)
      (Jobs.vectorReply x.v.frame ((long L x hz).body.run h.f))

theorem charged (hp : (VectorEntry.size h.x.j e)^32768 + work ≤ budget)
    (p : PaidLarge (h := h) L H) :
    Installed (h := h) (TerminalEntry.install L hp) (threshold H) := by
  intro x
  dsimp only [leafAnswer,TerminalEntry.install]
  split
  · rename_i hz
    exact ⟨fun g => (g hz).elim,fun _ => p x hz⟩
  · rename_i hz
    exact ⟨fun _ => ⟨rfl,rfl⟩,fun g => (hz g).elim⟩

end GI.LogSquared.Wide.Wire.Payload.Motion
end
