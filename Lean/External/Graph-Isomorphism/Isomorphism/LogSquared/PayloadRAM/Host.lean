module

public import Isomorphism.LogSquared.CarrierRAM.Supply
public import Isomorphism.LogSquared.LinearRAM.Tables

@[expose] public section

/-! # The common channels of an auxiliary activation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload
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

structure Host (e : ℕ) where
  x : Wire.Job
  c : Rules
  w : ℕ
  u : ℕ
  n : ℕ
  work : ℕ
  calls : ℕ
  U : Early.Space x.F c w u n e
  T : Focused.TablesAt x.F c w u n work calls
  fee : ℕ
  f : Inputs x.F c w u
  P : (arena x.F e x.hd).Program (Wide.reply (F := x.F) (c := c) (w := w) (u := u))
  valid : ∀ i, Wide.valid i (f i)
  good : ∀ z, (arena x.F e x.hd).Good z ((P.execute z).run f)

namespace Host
variable (h : Host e)

abbrev extra := jobs h.x.F e h.x.hd
abbrev tree := arena h.x.F e h.x.hd

def W : GI.Quartic.OrdinaryRAM.Wire h.tree
    (Wide.reply (F := h.x.F) (c := h.c) (w := h.w) (u := h.u)) where
  input
    | .inl z => Job.message z
    | .inr z => true :: (envelope h.x.F e h.x.hd).input z
  output
    | .inl z => z.job.encodeReply
    | .inr z => (envelope h.x.F e h.x.hd).output z
  question z := ShortRead.Second.question h.x.j.measure z.val.val
  answer z := z.val.val.wireReply

abbrev port : Sweep.Port :=
  ⟨h.x.d,h.x.j,h.x.F,h.c,h.w,h.u,h.n,h.work,h.calls,h.T,h.f,Local.outside h.W h.f⟩

abbrev records (C : Code) (z : h.extra.Job) {a b : ℕ}
    (act : Wide.Action (h.P.recall (.inr z)) a b) :=
  Report h.W h.P h.f C z act

abbrev returned (z : h.tree.Node) := (h.P.execute z).run h.f
abbrev issued (z : h.tree.Node) : Script := [(true :: h.W.input z,h.W.result h.P h.f z)]

end Host

end GI.LogSquared.Wide.Wire.Payload
end
