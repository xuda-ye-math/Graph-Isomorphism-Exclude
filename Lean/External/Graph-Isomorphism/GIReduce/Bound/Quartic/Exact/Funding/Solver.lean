module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Quartic.Exact.Funding.Bounds
public import GIReduce.Bound.Quartic.Exact.Funding.Residual

@[expose] public section

/-!
# A uniform exact solver for degree-dependent call tariffs

The hard branch runs with its own proved tariff. Relabel its requests
once, before installing the two linear exits. The final scope uses a
fixed monomial at the square request scale.
-/

noncomputable section

namespace GI.Quartic.Exact.Funding

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Quartic.Model (budgeted plan width core bounds rules)

def Capped (b : Monomial) (c : ℕ → Monomial) : Prop :=
  ∀ d, 5 ≤ d → ∀ n, 16 ≤ n →
    (c d).eval (Scales.mk d).P n ≤ b.eval (requestScale d) n

variable {d : ℕ} (base : Raised.Plan) (k : ℕ) (find w b : Monomial) (r : Tables.Rates)

def fixed := budgeted base k find w (cover b) r

abbrev Actions (c : ℕ → Monomial) :=
  ∀ d (hd : 5 ≤ d),
    let t := budgeted base k find w (c d) r
    Frame.Quartic.Active (plan t k) (width t k) hd k

variable (main : GI.CFSG.Factors) (c : Monomial) (hd : 5 ≤ d)
    (A : let t := budgeted base k find w c r
         Frame.Quartic.Active (plan t k) (width t k) hd k)

theorem scope :
    SameScope (hardRules base k find w c r) (hardRules base k find w (cover b) r) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def raw : Ordinary.Exact.Residual (hardRules base k find w c r) d hd :=
  let t := budgeted base k find w c r
  let C := core t k main hd
  let h := bounds t k
  Frame.Quartic.residual C h C.top (C.dispatch h A)

theorem raw_correct : (raw base k find w r main c hd A).Correct :=
  let t := budgeted base k find w c r
  let C := core t k main hd
  let h := bounds t k
  Frame.Quartic.residual_correct C h C.top (C.dispatch h A)

theorem raw_local : Local (raw base k find w r main c hd A) :=
  let t := budgeted base k find w c r
  let C := core t k main hd
  let h := bounds t k
  Frame.Quartic.residual_priced C h C.top (C.dispatch h A)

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

end GI.Quartic.Exact.Funding
