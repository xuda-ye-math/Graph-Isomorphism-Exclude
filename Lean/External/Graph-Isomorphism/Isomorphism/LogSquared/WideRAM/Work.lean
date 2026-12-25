module

public import Isomorphism.LogSquared.WideRAM.Visible
public import Isomorphism.First.Quartic.Ordinary.ChildTop.Transport
public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Register

@[expose] public section

/-! # One ordinary traversal for the terminal and whole passes -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

/-- The response field is used in the mathematical trace only. The machine
sees a question followed by the single bit string of the actual reply. -/
structure AnswerAt (c : Rules) (w : ℕ) {n : ℕ} (z : Short n) where
  answer : Projections c w → Responses → ℕ → z.Reply
  good : ∀ P f e, (∀ d h (u : Faithful.Input d), u.Good (f d h u)) → z.Good (answer P f e)

structure Job where
  d : ℕ
  hd : 5 ≤ d
  j : Internal d
  compact : j.Compact
  F : Frame j
  exact : F.Exact
  point : FrameTable.Pointwise F
  site : ∀ {c : Rules} {w : ℕ} (z : Wide.Packet F c w), AnswerAt c w z.val

namespace Job

def full (x : WholeJob) : Job where
  d := x.d
  hd := x.hd
  j := x.j
  compact := x.compact
  F := whole x.j
  exact := whole_exact _
  point := FrameTable.whole_pointwise _
  site z := ⟨fun P f e => (x.site z).answer P f e,fun P f e => (x.site z).good P f e⟩

variable (A : Family c w) (P : Projections c w) (f : Responses) (e : ℕ) (x : Job)
abbrev Ask (c : Rules) (w : ℕ) := Wide.Packet x.F c w
def script := (A.use x.d x.hd).expand x.j x.F x.exact
def responses (z : x.Ask c w) := (x.site z).answer P f e
def pair (z : x.Ask c w) := (ShortRead.Second.question x.j.measure z.val,
  z.val.wireReply (x.responses P f e z))
def exchange (z : x.Ask c w) := [x.pair P f e z]

end Job

end GI.LogSquared.Wide.Wire
end
