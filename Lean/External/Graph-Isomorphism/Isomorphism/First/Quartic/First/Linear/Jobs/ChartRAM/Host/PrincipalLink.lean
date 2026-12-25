module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.Principal

@[expose] public section

/-!
# Removing the accounting cast of the principal controller

The stored principal mass equals the sum of the row weights. Rewriting
this equality in the type of the controller only changes its ledger.
The displayed action and its visits are preserved by transport.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Quartic.OrdinaryRAM.Regular

open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open GI.Bound GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

namespace Host

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    (S : Core t hd k) (price : Mixed.Budget t e)
    (ha : 126 ≤ t.a) (allotted : Raised.Late.Available t (lateTable t) j)
    (P : Plan R t e hd k) (f : R.ShortAnswers t.rules)
    (good : ∀ q : R.Request t.rules, q.val.Good (f q))
    (L : First R t hd k) (b : L.Saved) (y : L.Chart) (hy : L.fits y)
    (path : L.reached (e := e) (.preliminary b y hy))
    (hb : L.ProbeValid b)

abbrev principalGo := P.recall (.inr (principalNode L b y hy path))
abbrev principalHandlers :=
  L.runStages (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e) S price ha allotted b y hy path
    (principalGo P L b y hy path)

universe w

private theorem mpr_heq {A B : Sort w} (e : A = B) (x : B) : HEq (e.mpr x) x := by
  subst B
  rfl

set_option maxHeartbeats 1500000 in
theorem principal_handlers :
    HEq (principalHandlers S price ha allotted P L b y hy path)
      (principalSite S price ha allotted P f good L b y hy path hb).handlers := by
  unfold principalHandlers
  rw [L.runStages_eq _ S price ha allotted b y hy path _ hb]
  unfold GI.Faithful.Ordinary.Frame.Enumeration.Linear.validReturns
  dsimp only
  refine HEq.trans (mpr_heq _ _) ?_
  delta Site.handlers Site.start Site.go Site.x Matching.Stage.fragment principalSite
    principalStage principalSetting Setting.ofCut GI.Faithful.Ordinary.Frame.Enumeration.Linear.matchPanel
    principalGo
  dsimp only
  rfl

end Host
end GI.Quartic.Large.Linear.Jobs.ChartRAM
