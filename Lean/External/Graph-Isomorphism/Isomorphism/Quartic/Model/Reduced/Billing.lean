module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GITheory.FPT.Classification
public import Isomorphism.Quartic.Model.Reduced.Remaining
public import Isomorphism.First.Quartic.Ordinary.Elementary.Cost.Arms
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Budget

@[expose] public section

/-!
# The common tariff for installed equations and auxiliary jobs

All degrees use the same billing plan. Only the call rate requires a
comparison theorem. The degree-specific rates on the other channels
reduce to the corresponding fixed expressions.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Installed

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open GI.RAM GI.Quartic.OrdinaryRAM GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan)
open GI.Quartic.Model.Installed (localPlan)
open GI.Quartic.Large.Linear
open Regular Regular.ElementaryControl

variable (main : GI.CFSG.Factors) {d N : ℕ} {hd : 5 ≤ d}
    (a : Invocation (installedAt main d hd))

open GI.Faithful.Ordinary.Frame
open Regular.Comparison

private theorem input_le (t : Raised.Plan) (k : ℕ) (find w c b : Bound.Monomial)
    (r : Tables.Rates) (layer : Routine) (N : ℕ) :
    Initial.incoming (plan (Frame.Enumeration.Model.budgeted t k find w c r) k) layer N ≤
      Initial.incoming (plan (Frame.Enumeration.Model.budgeted t k find w b r) k) layer N := le_rfl

private theorem allowance_le (t : Raised.Plan) (k : ℕ) (find w c b : Bound.Monomial)
    (r : Tables.Rates) (N : ℕ) :
    Cost.allowance (plan (Frame.Enumeration.Model.budgeted t k find w c r) k) N ≤
      Cost.allowance (plan (Frame.Enumeration.Model.budgeted t k find w b r) k) N := le_rfl

private theorem aux_eq (t : Raised.Plan) (k : ℕ) (find w c b : Bound.Monomial)
    (r : Tables.Rates) (s : Raised.Plan) (N V C : ℕ) :
    Invocation.auxSourcePrice (plan (Frame.Enumeration.Model.budgeted t k find w c r) k) s N V C =
      Invocation.auxSourcePrice (plan (Frame.Enumeration.Model.budgeted t k find w b r) k) s N V C := rfl

private theorem domain_eq (t : Raised.Plan) (k : ℕ) (find w c b : Bound.Monomial)
    (r : Tables.Rates) :
    OrbitSolver.domain (plan (Frame.Enumeration.Model.budgeted t k find w c r) k) =
      OrbitSolver.domain (plan (Frame.Enumeration.Model.budgeted t k find w b r) k) := rfl

theorem installed_charge (y : Frame.Mixed.Ticket a.R _) (layer : Routine)
    (hN : a.credit ≤ N) (hy : a.visited y) :
    Cost.Charge (a.site y) (billing base 0 0) layer N :=
  ⟨a.billedEvents y hN hy (billing_covers base 0 0 hd),
    input_le base 0 GI.Vector.Homogeneous.Relative.corePrice
      (Model.Installed.work 0) (Model.Installed.calls 0 d)
      (Exact.Funding.cover (Model.Installed.bound 0)) (Model.Installed.rates 0) layer N,
    allowance_le base 0 GI.Vector.Homogeneous.Relative.corePrice
      (Model.Installed.work 0) (Model.Installed.calls 0 d)
      (Exact.Funding.cover (Model.Installed.bound 0)) (Model.Installed.rates 0) N,
    domain_eq base 0 GI.Vector.Homogeneous.Relative.corePrice
      (Model.Installed.work 0) (Model.Installed.calls 0 d)
      (Exact.Funding.cover (Model.Installed.bound 0)) (Model.Installed.rates 0)⟩

theorem installed_within (z : a.X.Job) (hz : a.reached z) (hN : a.credit ≤ N)
    {V C : ℕ} (hv : (Jobs.packetAt z).word.length ≤ V)
    (hc : ∀ v : a.X.Job, ((Jobs.packetAt v).output ((a.P.execute (.inr v)).run a.f)).length ≤ C) :
    Jobs.Visible.Within a.P a.f z (a.auxStep z)
      (Invocation.auxSourcePrice (billing base 0 0) (billing base 0 0) N V C) := by
  have h := a.aux_within z (billing_covers base 0 0 hd) hz hN hv hc
  have e := aux_eq base 0 GI.Vector.Homogeneous.Relative.corePrice
      (Model.Installed.work 0) (Model.Installed.calls 0 d)
      (Exact.Funding.cover (Model.Installed.bound 0)) (Model.Installed.rates 0) (billing base 0 0) N V C
  exact e ▸ h

open GI.RAM.Formula Regular.Layers

theorem auxiliary_polynomial (s : Raised.Plan) {V C : ℕ → ℕ} (hv : Poly V) (hc : Poly C) :
    Poly (fun N => Invocation.auxSourcePrice s s N (V N) (C N)) := by
  have h := capacity_poly s
  have head := (((Poly.const 2).add Poly.input).add Poly.input).add Poly.input
  have reg := (power_poly 5).comp ((Initial.power_poly' s.domain).add (Poly.const 2))
  have replies := (hc.add reg).add (Initial.response_poly s)
  exact ((head.add hv).add h).add (h.mul (((Poly.const 2).mul replies).add (Poly.const 1)))

/-- Both constants precede the classification witness, degree and invocation. -/
theorem auxiliary_price {V C : ℕ → ℕ} (hv : Poly V) (hc : Poly C) :
    ∃ A b : ℕ, ∀ (main : GI.CFSG.Factors) (d : ℕ) (hd : 5 ≤ d)
      (a : Invocation (installedAt main d hd)) (N : ℕ), a.credit ≤ N →
      ∀ z : a.X.Job, a.reached z → (Jobs.packetAt z).word.length ≤ V N →
      (∀ v : a.X.Job, ((Jobs.packetAt v).output ((a.P.execute (.inr v)).run a.f)).length ≤ C N) →
      Jobs.Visible.Within a.P a.f z (a.auxStep z) (A * N^b) := by
  obtain ⟨A,b,h⟩ := auxiliary_polynomial (billing base 0 0) hv hc
  refine ⟨A,2*b,?_⟩
  intro main d hd a N hN z hz hword hreply l hl
  refine ((installed_within main a z hz hN hword hreply l hl).trans (h N)).trans ?_
  have htwo := a.two hN
  have hm := Nat.mul_le_mul_left N htwo
  rw [Nat.pow_mul, Nat.pow_two]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end GI.Quartic.Model.Reduced.Installed
