module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.PrincipalLink
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.Stamp

@[expose] public section

/-!
# Posting a principal chart after a valid probe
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

variable {r : Tables.Rates} (T : ∀ d, 5 ≤ d → Tables.Reduction r d)
    (hr : t.rates = r) (ht : HEq S.tables (T d hd))
include hr ht hb good

set_option maxHeartbeats 1200000 in
theorem principal_display :
    GI.Quartic.Large.Linear.Jobs.Visible.Displays P f (principalNode L b y hy path)
      (L.chart (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e) (L.runStages (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e) S price ha allotted)
        b y hy path (P.recall (.inr (principalNode L b y hy path)))) (Supports T) := by
  apply display
  unfold principalNode
  rw [principal_word]
  let x := principalSite S price ha allotted P f good L b y hy path hb
  have he := principal_handlers S price ha allotted P f good L b y hy path hb
  have h := x.postedAt T ⟨hr,ht⟩ (principalHandlers S price ha allotted P L b y hy path)
    (L.task.total_mass L.frame).symm he
  exact h

end Host
end GI.Quartic.Large.Linear.Jobs.ChartRAM
