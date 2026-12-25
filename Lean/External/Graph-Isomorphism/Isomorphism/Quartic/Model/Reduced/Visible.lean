module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GITheory.Bound.Enumeration.Scale
public import GITheory.FPT.Classification
public import Isomorphism.Quartic.Model.Reduced.Prepay
public import Isomorphism.First.Enumeration.Paid
public import Isomorphism.First.Quartic.Ordinary.Residual.Paid

@[expose] public section

/-!
# The credited replay with visible ordinary child frames

The preparation computes the first top action from the physical
entry. Every subsequent ordinary call is transmitted with its own
top action. The machine consumes the same tape as the original
query. Its polynomial price includes the initial enumeration charge.
-/

open scoped GI.Vector.Affine.Job.Seed.DirectTables

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Kernels

open GI.Bound GI.Faithful GI.Faithful.Ordinary
open GI.RAM GI.RAM.FrameTable.Promotion
open GI.Faithful.Ordinary.Frame.Enumeration.Model (budgeted core bounds)
open GI.Enumeration.Exact.Funding (Actions raw scope original SameScope prepaid prefund)

variable (K : Kernels) (base : Frame.Raised.Plan) (k : ℕ) (find w b : Monomial)
    (r : Tables.Rates) (main : GI.CFSG.Factors)
    (c : ℕ → Monomial) (A : Actions base k find w r c) (m : ℕ)

def FundedVisible : Prop :=
  ∀ d (hd : 5 ≤ d),
    let t := budgeted base k find w (c d) r
    let S := core t k main hd
    let h := bounds t k
    K.ReadyVisible S h (Frame.Enumeration.Core.top S) (Frame.Enumeration.Core.dispatch S h (A d hd)) m

/-- Transfer the execution across the change in call allowance before
instantiating the large solver term. This keeps the proof independent
of the internal expansion of the ordinary service. -/
theorem transferRun (P : Prepare m) {p q : Rules} {d : ℕ} {hd : 5 ≤ d}
    (a : SameScope p q) (X : Ordinary.Exact.Residual p d hd)
    (run : ∀ (j : Internal d) (F : Frame j) (he : F.Exact), Large.Entry F → j.Compact →
      ∀ (hh : F.Hard hd p) (f : Large.Linear.Answers F p),
      (∀ z : F.Request p, z.val.Good (f z)) →
      let x := X.expand j F he hh
      ∀ v out, Large.Linear.Visit f v out (Large.Replay.start F) (.charge (GI.Enumeration.workScale d) x) →
        ∀ s : State, Ports (6+m) s → s.reg 26 = Codec.nat.put d →
          RunsTo (P.paidCode K) (s.set 0 v) (s.set 0 out)
            (P.coefficient K * (2+d+(GI.Enumeration.workScale d+x.localCost f)+v.length)^P.exponent K))
    (j : Internal d) (F : Frame j) (he : F.Exact) (entry : Large.Entry F) (hc : j.Compact)
    (hh : F.Hard hd (prepaid q)) (f : Large.Linear.Answers F (prepaid q))
    (hf : ∀ z : F.Request (prepaid q), z.val.Good (f z)) :
    let y := (prefund (a.transfer X)).expand j F he hh
    ∀ v out, Large.Linear.Visit f v out (Large.Replay.start F) y →
      ∀ s : State, Ports (6+m) s → s.reg 26 = Codec.nat.put d →
        RunsTo (P.paidCode K) (s.set 0 v) (s.set 0 out)
          (P.coefficient K * (2+d+y.localCost f+v.length)^P.exponent K) := by
  let hh' := a.obstructed F (original F hh)
  let x := X.expand j F he hh'
  let g := a.restrict (GI.Enumeration.Exact.Funding.unpaid f)
  intro y v out seen s hs hd'
  have visible := (a.credited_visit f (F := F) (u := Large.Replay.start F)
    (v := v) (out := out) x).mp seen
  have eq : y.localCost f = GI.Enumeration.workScale d + x.localCost g := a.credited_cost f x
  rw [eq]
  exact run j F he entry hc hh' g (a.credited_good f hf) v out visible s hs hd'

def visibleResidual (P : Prepare m) (ok : K.FundedVisible base k find w r main c A m) :
    Large.Linear.Residual m (GI.Enumeration.Paid.hard base k find w b r main c A) Large.Entry where
  code := P.paidCode K
  A := P.coefficient K
  b := P.exponent K
  run d hd :=
    let t := budgeted base k find w (c d) r
    let S := core t k main hd
    let h := bounds t k
    K.transferRun m P (scope base k find w b r (c d)) (raw base k find w r main (c d) hd (A d hd))
      (K.paid_run P S h (Frame.Enumeration.Core.top S) (Frame.Enumeration.Core.dispatch S h (A d hd)) (ok d hd))

end GI.Quartic.OrdinaryRAM.Kernels
