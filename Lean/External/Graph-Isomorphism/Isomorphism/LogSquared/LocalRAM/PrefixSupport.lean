module

public import Isomorphism.LogSquared.LocalRAM.MeetingEnd

@[expose] public section

/-! # The local prefix precedes all continuations, even a silent failure -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.Local

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Driver (frame)

open GI.Tasks
universe u v

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.LogSquared.Wide
variable {d w u' e a b m : ℕ} {j : Internal d} {F : Frame j} {c : Rules}
    {B : Branch.{u,v,0}} {x : B.Node}
    {W : Wire B (Wide.reply (F := F) (c := c) (w := w) (u := u'))}
    {P : B.Program (Wide.reply (F := F) (c := c) (w := w) (u := u'))}
    {f : Inputs F c w u'} {l : Script}
    {Y : Type} {good : Y → Prop} {guard : Prop} {mass eqns work calls : ℕ}

variable {Z : Type} {done : Z → Prop} {a₀ b₀ : ℕ}

theorem Supports.prefix (test : Dialogue F c w u' Y) (ok : ∀ f, Checks f test → good (test.run f))
    (bound : ∀ f, test.localCost f ≤ a₀ ∧ (test.requests f).length ≤ b₀)
    (next : ∀ v, Fragment (P.recall x) Z (fun w => good v → done w) True mass 0 work calls)
    {spec : Z → Script → Prop} (h : Supports W P f (next (test.run f)) spec) :
    Supports W P f (Fragment.afterLocal (P.recall x) test good ok bound next)
      (fun out s => ∃ t, s = events test f (outside W f) ++ t ∧ spec out t) := by
  obtain ⟨t,log,yes⟩ := h
  refine ⟨_,Reports.prefix test ok bound next log,t,rfl,?_⟩
  simp only [Fragment.afterLocal,Query.run_bind]
  exact yes

theorem Supports.charge (fee : ℕ)
    {D : Fragment (P.recall x) Y good guard mass eqns work calls}
    {spec : Y → Script → Prop} (h : Supports W P f D spec) :
    Supports W P f (D.charge fee) spec := h

end GI.LogSquared.Feedback.Local
end
