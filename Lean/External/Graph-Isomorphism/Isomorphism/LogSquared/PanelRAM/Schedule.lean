module

public import Isomorphism.LogSquared.PanelRAM.Ordinary
public import Isomorphism.LogSquared.PanelRAM.Centers

@[expose] public section

/-! # Only queries in the actual chart transcript contribute to the script -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Panel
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
open Jobs.ChartRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {h : Host e} {main : GI.CFSG}
namespace Visit
variable (z : Visit h main)

structure Schedule where
  events : z.y.TestAt → Script
  matching : ∀ t, events (.matching t) = h.port.log (z.t.piece (.matching t)).body
  ordinary : ∀ u, Ordinary z.y.setting h.x.hd z.y.mask u (events (.ordinary u)) (z.value (.ordinary u))
  centers : ∀ hs p, Center z.y.setting h.x.hd z.y.mask hs p (events (.centers p)) (z.value (.centers p))
  trace : ∀ t ∈ z.tests z.transcript, z.Traced t (events t)

theorem selected_center (p : z.y.Pair) (hp : .centers p ∈ z.tests z.transcript) :
    z.y.C.selected = true := by
  by_contra hn
  unfold tests transcript Cover.Chart.transcript Cover.Chart.run at hp
  rw [ite_eq_right hn] at hp
  change GI.Abelian.Preliminary.Stage.centers p ∈
    [GI.Abelian.Preliminary.Stage.ordinary z.y.setting.simple] at hp
  simp at hp

theorem scheduled : Nonempty z.Schedule := by
  choose step recd ans using z.ordinary
  have all (p : z.y.Pair) : ∃ l : Script, ∀ hs : z.y.C.selected = true,
      z.Traced (.centers p) l ∧ Center z.y.setting h.x.hd z.y.mask hs p l (z.value (.centers p)) := by
    by_cases hs : z.y.C.selected = true
    · obtain ⟨l,hl⟩ := z.centers hs p
      exact ⟨l,fun _ => hl⟩
    exact ⟨[],fun h => (hs h).elim⟩
  choose last valid using all
  let log : z.y.TestAt → Script
    | .matching t => h.port.log (z.t.piece (.matching t)).body
    | .ordinary t => step t
    | .centers p => last p
  refine ⟨log,fun _ => rfl,ans,fun hs p => (valid p hs).2,?_⟩
  intro t ht
  cases t with
  | ordinary u => exact recd u
  | centers p => exact (valid p (z.selected_center p ht)).1
  | matching u =>
    have he := Stages.no_matching z.y.go (z.t.piece (.matching u)) (z.t.inside h.f _ ht) h.f
    unfold Traced Local.Reports
    erw [he]
    exact Local.Capture.external (z.t.piece (.matching u)).body

namespace Schedule
variable {z} (s : z.Schedule)
abbrev log (p : z.Program) := (z.tests p).flatMap s.events
abbrev script := s.log z.transcript

theorem captured :
    Local.Capture h.W h.P h.f z.y.node z.t.body (z.t.visits h.f) s.script :=
  Local.Capture.substitute (W := h.W) (P := h.P) (f := h.f) (x := z.y.node) z.transcript
    (fun i => (z.t.piece i).body) (v := fun i => (z.t.piece i).visits h.f)
    (s := s.events) s.trace

end Schedule
end Visit

end GI.LogSquared.Wide.Wire.Payload.Panel
end
