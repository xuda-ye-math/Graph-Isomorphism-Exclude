module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Limits.Attachment
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Limits.Chart

@[expose] public section

/-!
# The auxiliary answer bound on every address

The comparison, probe and recursive ports use their correctness
predicates. The other cases were checked directly on their programs
where those predicates are conditional.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.Visible.Limits

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U)

theorem reply_bound (hn : a.credit ≤ N) (actual : UsesAttachments a) (z : a.X.Job) :
    Short a (answerBound t e N) z := by
  rcases z with (⟨⟨u,F,he,scope,x,hx,w⟩,path⟩|y)|(y|y)
  · let L : First a.R t hd k := ⟨u,F,he,scope,x,hx⟩
    cases w with
    | compare i s r => exact comparison_short a hn L i s r path
    | probe i => exact probe_short a hn L i path
    | preliminary b y hy => exact principal_short a hn L b y hy path
  · exact orbit_short a hn y
  · exact recursive_short a hn y
  exact attachment_short a hn actual y

end GI.Quartic.Large.Linear.Jobs.Visible.Limits

