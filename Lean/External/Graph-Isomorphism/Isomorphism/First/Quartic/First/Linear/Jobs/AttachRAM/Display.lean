module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Source
public import Isomorphism.First.Quartic.First.Linear.Jobs.Join.Scale
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Budget

@[expose] public section

/-!
# Recognizing the attachment port

Only the final auxiliary address has the attachment tag. The gate
comes from reachability at that address, with no change to its wire.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open GI.Bound GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {ρ : Tables.Rates} (T : ∀ d, 5 ≤ d → Tables.Reduction ρ d)
    {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U) (large : 126 ≤ t.a)
    (eq : a.I.attachment = GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment.actions a.R U.S U.h large GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment.copies_at_root)
    (gate : ∀ y : GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment a.R t e, a.reached (.inr (.inr y)) → y.gate)
    (rate : t.rates = ρ) (actual : HEq U.S.tables (T d hd))

include eq gate rate actual

theorem attachment (y : GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment a.R t e) (hy : a.reached (.inr (.inr y))) :
    let z : a.X.Job := .inr (.inr y)
    Jobs.Visible.Displays a.P a.f z (a.auxStep z) (Supports T) := by
  let z : a.X.Job := .inr (.inr y)
  let x : Scene := ⟨Join.Query.ofAttachment y,hd,k,_,U.S,U.h,large,GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment.copies_at_root y,
    gate y hy,a.P,a.f,a.hf⟩
  change Jobs.Visible.Displays a.P a.f z (a.I.attachment y (a.P.recall (.inr z))) (Supports T)
  rw [eq]
  exact x.displays T ⟨rate,actual⟩

theorem display (z : a.X.Job) (hz : a.reached z) (tag : (packetAt z).kind = .attachment) :
    Jobs.Visible.Displays a.P a.f z (a.auxStep z) (Supports T) := by
  rcases z with (⟨⟨u,F,he,scope,x,hx,w⟩,path⟩|o)|(v|y)
  · cases w with
    | compare b s t => exact nomatch (show Kind.vector = .attachment from tag)
    | probe b => exact nomatch (show Kind.vector = .attachment from tag)
    | preliminary b j hj => exact nomatch (show Kind.chart = .attachment from tag)
  · exact nomatch (show Kind.chart = .attachment from tag)
  · exact nomatch (show Kind.vector = .attachment from tag)
  · exact attachment T a large eq gate rate actual y hz

end GI.Quartic.Large.Linear.Jobs.AttachRAM
