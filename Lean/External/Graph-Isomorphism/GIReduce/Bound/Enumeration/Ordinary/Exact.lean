module

public import GIReduce.Bound.Enumeration.Ordinary.Funding
public import GIReduce.Bound.Quartic.Exact.Funding.Compare

@[expose] public section

/-!
# Homogeneous call budgets and the exact residual solver
-/

open scoped GI.Vector.Affine.Job.Seed.DirectTables

noncomputable section

namespace GI.Enumeration.Exact.Funding

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Faithful.Ordinary.Frame.Enumeration.Model (seed plan budgeted)

export GI.Quartic.Exact.Funding (Below cover)
namespace Below
export GI.Quartic.Exact.Funding.Below (same from_eval)
end Below

variable {β : ℕ} [GI.Enumeration.Cells β]

variable (base : Raised.Plan) (k : ℕ) (find w c : Monomial) (r : Tables.Rates)

def hardRules : Rules :=
  (plan (budgeted base k find w c r) k).rules.aggregate

private def calls (t : Raised.Plan) (c : Monomial) : Monomial :=
  let u := Coverage.prepare t
  let cc := c.substitute (Reserve.size u)
  let extra := Coverage.localRate u (compareRate t) (Top.rules t.rates)
  let one := ((t.other.prices.calls.plus cc).plus extra.prices.calls).plus
    ((Raised.comparisonCalls u.a u.domain u.rates).plus ⟨0,1⟩)
  Rules.visitPower.product (((Monomial.mk 0 4).substitute u.domain).product one)

theorem calls_bound {d : ℕ} (_hd : 5 ≤ d) (b : Monomial)
    (h : ∀ n, 16 ≤ n → c.eval (Scales.mk d).P n ≤ b.eval (requestScale d) n) :
    Below (Scales.mk d).P (requestScale d)
      (hardRules base k find w c r).prices.calls
      (hardRules base k find w (cover b) r).prices.calls := by
  let t := seed base k
  change Below (Scales.mk d).P (requestScale d) (calls t c) (calls t (cover b))
  have eq := Below.same (show (Scales.mk d).P ≤ requestScale d from le_rfl)
  have hu := request_pos d
  have hm := Below.from_eval (Scales.mk d).P_pos (two_le_request d) h
  have hc := hm.substitute (eq (Reserve.size (Coverage.prepare t))) hu
  exact (eq _).product ((eq _).product
    ((((eq _).plus hc hu).plus (eq _) hu).plus (eq _) hu))

theorem request_bound {d : ℕ} (hd : 5 ≤ d) (b : Monomial)
    (h : ∀ n, 16 ≤ n → c.eval (Scales.mk d).P n ≤ b.eval (requestScale d) n)
    (j : Internal d) :
    localCalls (hardRules base k find w c r) j ≤
      (hardRules base k find w (cover b) r).prices.calls.eval (requestScale d) j.measure :=
  (calls_bound base k find w c r hd b h).eval ((by decide : 0 < 16).trans_le j.min_measure)

end GI.Enumeration.Exact.Funding

namespace GI.Enumeration.Exact.Funding

open GI.Bound GI.Faithful GI.Faithful.Ordinary

structure SameScope (p q : Rules) : Prop where
  work : p.prices.work = q.prices.work
  bits : p.prices.bits = q.prices.bits
  ambient : p.ambient = q.ambient
  base : p.base = q.base
  index : p.index = q.index

variable {p q : Rules} {d : ℕ} {hd : 5 ≤ d}

def Local (A : Ordinary.Exact.Residual p d hd) : Prop :=
  ∀ j (F : Frame j) (he : F.Exact) (h : F.Hard hd p) (f : ∀ z : F.Request p, z.val.Reply),
    Query.Within (fun z => z.val.measure) f (A.expand j F he h)
      (Frame.Enumeration.limits p j)

def Public (A : Ordinary.Exact.Residual p d hd) : Prop :=
  ∀ j (F : Frame j) (he : F.Exact) (h : F.Hard hd p) (f : ∀ z : F.Request p, z.val.Reply),
    Query.Within (fun z => z.val.measure) f (A.expand j F he h)
      (GI.Enumeration.limits p.prices d j.measure)

namespace SameScope

variable (h : SameScope p q) {j : Internal d} (F : Frame j)

include h in
theorem obstructed (v : F.Hard hd q) : F.Hard hd p := by
  refine ⟨v.blocked,fun hf => v.tooLarge ?_⟩
  simpa only [Frame.Fits,h.ambient,h.index] using hf

include h in
theorem accepted {r : Short d} (v : F.Allowed p r) : F.Allowed q r := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [← h.bits]
    exact v.bits
  · rw [← h.ambient]
    exact v.top
  · rw [← h.base]
    exact v.degree
  · rw [← h.index]
    exact v.index

def relabel (z : F.Request p) : F.Request q := ⟨z.val,h.accepted F z.property⟩

variable (A : Ordinary.Exact.Residual p d hd)

def transfer : Ordinary.Exact.Residual q d hd where
  expand j F he hh := Query.reindex (h.relabel F) (A.expand j F he (h.obstructed F hh))

theorem correct (ha : A.Correct) : (h.transfer A).Correct := by
  intro j F he hh f hf
  let D := A.expand j F he (h.obstructed F hh)
  have huv := Query.reindex_run (h.relabel F) f D
  have hr := Query.reindex_requests (h.relabel F) f D
  exact huv.symm ▸ ha j F he (h.obstructed F hh) (fun z => f (h.relabel F z))
    (fun z hz => hf (h.relabel F z) (hr.symm ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))

theorem priced (ha : Local A)
    (hc : ∀ j : Internal d, Frame.Enumeration.localCalls p j ≤
      q.prices.calls.eval (requestScale d) j.measure) : Public (h.transfer A) := by
  intro j F he hh f
  have v := Query.reindex_within (h.relabel F) f (bits := fun z => z.val.measure)
    (ha j F he (h.obstructed F hh) (fun z => f (h.relabel F z)))
  refine ⟨?_, v.2.1.trans (hc j), fun z _ =>
    z.property.bits.trans (q.prices.bits.monotone le_rfl le_rfl)⟩
  have hw : Frame.Enumeration.localWork p j = q.prices.work.eval (workScale d) j.measure := by
    rw [Frame.Enumeration.localWork,h.work]
  exact v.1.trans hw.le

end SameScope

theorem lower_priced (A : Ordinary.Exact.Residual p d hd) (b : ℕ) (ha : Public A) :
    Priced (A.lower b) :=
  Frame.Enumeration.lower_priced A b ha

end GI.Enumeration.Exact.Funding

namespace GI.Enumeration.Exact.Funding

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration.Model (budgeted plan width core bounds rules)

def Capped (b : Monomial) (c : ℕ → Monomial) : Prop :=
  ∀ d, 5 ≤ d → ∀ n, 16 ≤ n →
    (c d).eval (Scales.mk d).P n ≤ b.eval (requestScale d) n

variable {d : ℕ} (base : Raised.Plan) (k : ℕ) (find w b : Monomial) (r : Tables.Rates)

def fixed := budgeted base k find w (cover b) r

variable {β : ℕ} [GI.Enumeration.Cells β]

abbrev Actions (c : ℕ → Monomial) :=
  ∀ d (hd : 5 ≤ d),
    let t := budgeted base k find w (c d) r
    Frame.Enumeration.Active (plan t k) (width t k) hd k

variable (main : GI.CFSG.Factors) (c : Monomial) (hd : 5 ≤ d)
    (A : let t := budgeted base k find w c r
         Frame.Enumeration.Active (plan t k) (width t k) hd k)

theorem scope :
    SameScope (hardRules base k find w c r) (hardRules base k find w (cover b) r) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def raw : Ordinary.Exact.Residual (hardRules base k find w c r) d hd :=
  let t := budgeted base k find w c r
  let C := core t k main hd
  let h := bounds t k
  Frame.Enumeration.residual C h (Frame.Enumeration.Core.top C) (Frame.Enumeration.Core.dispatch C h A)

theorem raw_correct : (raw base k find w r main c hd A).Correct :=
  let t := budgeted base k find w c r
  let C := core t k main hd
  let h := bounds t k
  Frame.Enumeration.residual_correct C h (Frame.Enumeration.Core.top C) (Frame.Enumeration.Core.dispatch C h A)

theorem raw_local : Local (raw base k find w r main c hd A) :=
  let t := budgeted base k find w c r
  let C := core t k main hd
  let h := bounds t k
  Frame.Enumeration.residual_priced C h (Frame.Enumeration.Core.top C) (Frame.Enumeration.Core.dispatch C h A)

def hard : Ordinary.Exact.Residual (hardRules base k find w (cover b) r) d hd :=
  (scope base k find w b r c).transfer (raw base k find w r main c hd A)

theorem hard_correct : (hard base k find w b r main c hd A).Correct :=
  (scope base k find w b r c).correct _ (raw_correct base k find w r main c hd A)

theorem hard_priced
    (hc : ∀ n, 16 ≤ n → c.eval (Scales.mk d).P n ≤ b.eval (requestScale d) n) :
    Public (hard base k find w b r main c hd A) :=
  (scope base k find w b r c).priced _ (raw_local base k find w r main c hd A)
    (request_bound base k find w c r hd b hc)

def solver : Ordinary.Exact.Solver (rules (fixed base k find w b r) k) d :=
  (hard base k find w b r main c hd A).lower (plan (fixed base k find w b r) k).rates.operation

theorem solver_correct : (solver base k find w b r main c hd A).Correct :=
  Ordinary.Exact.Residual.lower_correct _ _ (hard_correct base k find w b r main c hd A)

theorem solver_priced
    (hc : ∀ n, 16 ≤ n → c.eval (Scales.mk d).P n ≤ b.eval (requestScale d) n) :
    Priced (solver base k find w b r main c hd A) :=
  lower_priced _ _ (hard_priced base k find w b r main c hd A hc)

end GI.Enumeration.Exact.Funding
