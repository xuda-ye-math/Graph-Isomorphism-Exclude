module

public import Isomorphism.LogSquared.ReplayRAM.Source

@[expose] public section

/-! # Always use the fixed direct solver inside its domain -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

namespace Source

variable (A : Source) {k : ℕ}

def radius (d : ℕ) := (d+2)^cutoff A.p.domains

theorem covers (d : ℕ) : d ≤ A.radius d :=
  (Nat.le_add_right _ 2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)

def branch (d : ℕ) (hd : 5 ≤ d) : Expansion A.p d where
  expand x hs hl :=
    if x.degree ≤ A.radius d then .charge (scale d ^ A.base.fee) (.done (A.base.answer x))
    else (A.expand d hd).expand x hs hl

theorem valid_branch (d : ℕ) (hd : 5 ≤ d) : (A.branch d hd).Correct := by
  intro x hs hl f answer
  by_cases h : x.degree ≤ A.radius d
  · simp only [branch,ite_eq_left h,Query.run]
    exact A.base.good x
  simp only [branch,ite_eq_right h] at answer ⊢
  exact A.valid d hd x hs hl f answer

theorem price_branch (d : ℕ) (hd : 5 ≤ d) :
    (A.branch d hd).Priced (A.a+A.base.fee) (A.b+0+1) A.m := by
  intro x hs hl f
  obtain ⟨time,size,bounds⟩ := A.prices d hd x hs hl f
  have cost : scale d ^ A.base.fee ≤ LogSquaredBudget A.base.fee 0 x.degree d := by
    rw [LogSquaredBudget.scale,pow_zero,mul_one]
  have cap := LogSquaredBudget.sum time cost
  by_cases h : x.degree ≤ A.radius d
  · simp only [branch,ite_eq_left h,Query.localCost,Query.requests,Nat.add_zero]
    exact ⟨(Nat.le_add_left _ _).trans cap,Nat.zero_le _,by simp⟩
  simp only [branch,ite_eq_right h]
  exact ⟨(Nat.le_add_right _ _).trans cap,size,bounds⟩

def fixed : Source :=
  ⟨A.p,A.base,A.branch,A.a+A.base.fee,A.b+0+1,A.m,A.valid_branch,A.price_branch⟩
end Source

end GI.LogSquared.Replay
end
