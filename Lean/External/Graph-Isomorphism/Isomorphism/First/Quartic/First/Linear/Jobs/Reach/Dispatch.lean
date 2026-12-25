module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Installed
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Cases

@[expose] public section

/-!
# Removing semantic guards from the installed auxiliary dispatch

A preliminary call has the probe value stored at the end of the
actual linear prefix. An attachment holds the actual collected table.
Both semantic checks therefore reduce to their positive branches
without requiring the RAM to decide either correctness predicate.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Installed

open GI.RAM GI.Quartic.OrdinaryRAM GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Faithful.Ordinary.Frame.Enumeration.Model (enough plan width)
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open GI.Quartic.Large.Linear.Jobs
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable (base : Raised.Plan) (k : ℕ) (main : GI.CFSG.Factors) (op : ℕ)
    {d : ℕ} {hd : 5 ≤ d}

variable (a : Invocation (install main (sources base k main op) d hd))

theorem eligible {z : a.X.Job} (hz : a.reached z) :
    Prepared.admissibleJob a.R (plan (localPlan base k op d) k) (width (localPlan base k op d) k) hd k z :=
  a.path_anchor (Prepared.admissibleJob a.R (plan (localPlan base k op d) k) (width (localPlan base k op d) k) hd k)
    a.ordinary_meets (a.auxiliary_meets (sources_gated base k main op a.R a.he a.hm)) hz

variable (L : GI.Quartic.Large.Linear.Jobs.First a.R (plan (localPlan base k op d) k) hd k)
    (b : L.Saved) (y : L.Chart) (hy : L.fits y)
    (path : L.reached (e := width (localPlan base k op d) k) (.preliminary b y hy))
    (hz : a.reached (atFirst L (.preliminary b y hy) path))

include hz in
theorem probe_valid : L.ProbeValid b := eligible base k main op a hz

include hz in
theorem principal_ready
    (go : L.respond (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments a.R (plan (localPlan base k op d) k)
      (width (localPlan base k op d) k)) (.preliminary b y hy) path) :
    let U := install main (sources base k main op) d hd
    a.I.principal L b y hy path go =
      L.validReturns _ U.S U.h.paths
        (L.matchPanel _ U.S U.h.paths (enough (localPlan base k op d) k) (U.h.late a.j))
        b y hy path go (probe_valid base k main op a L b y hy path hz) :=
  L.returns_eq _ _ _ _ b y hy path go _

theorem attachment_ready (z : GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment a.R (plan (localPlan base k op d) k) (width (localPlan base k op d) k))
    (hz : a.reached (.inr (.inr z))) (go : z.Callback hd k) :
    let U := install main (sources base k main op) d hd
    a.I.attachment z go =
      z.readyAction U.S U.h (enough (localPlan base k op d) k)
        (GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment.copies_at_root z) go (attachment_gate base k main op a z hz) :=
  z.action_on_good _ _ _ _ go _

end GI.Quartic.Model.Installed
