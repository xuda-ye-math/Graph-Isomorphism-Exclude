module

public import GIReduce.Bound.LogSquared.Listed.Index

@[expose] public section

/-!
# Passing the remaining projection to a one-position solver

All remaining layers are treated on this one cover. This conversion
is outside the loop and pays for both lists on the way back.
-/

set_option autoImplicit false
namespace GI.LogSquared.Listed
open GI.Faithful GI.Faithful.Layer GI.FiniteAlgebra.Transport
variable {d cap : ℕ} (t : TopQuestion d) (K : Cyclic.Block)

open GI.LogSquaredBudget (domain coefficient sum product power)
variable {k j N M a b : ℕ}

structure One (d j : ℕ) where
  run (N : ℕ) (t : TopQuestion d) : SmallIndex j N t → t.J.cyclicLifts = [] → t.q = 1 →
    t.Reply × ℕ

namespace One
variable (hd : 5 ≤ d) (R : One d (j+3)) (e : ℕ)

def Correct (S : One d j) :=
  ∀ n (x : TopQuestion d) h he hq, x.Good (S.run n x h he hq).1

def Priced (S : One d j) (a b : ℕ) :=
  ∀ n x h he hq, (S.run n x h he hq).2 ≤ LogSquaredBudget a b n d

def plain : Cyclic.Plain d j where
  run n x h he :=
    let z := R.run (n^195) (single x hd) (small x hd h he) rfl rfl
    (read x hd z.1,z.2 + (n+2)^e)

theorem correct (hr : R.Correct) : (plain hd R e).Correct := by
  intro n x h he
  exact good x hd (hr _ _ (small x hd h he) rfl rfl).1

theorem priced (hp : R.Priced a b) : (plain hd R e).Priced a (198*b+e+1) := by
  intro n x h he
  have hn : n^195 ≤ Bound.Monomial.eval ⟨0,195⟩ (scale d) (n+2) := by
    simpa [Bound.Monomial.eval] using Nat.pow_le_pow_left (Nat.le_add_right n 2) 195
  have hw := (hp _ _ (small x hd h he) rfl rfl).trans (nested hn)
  have hl := sum hw (Exact.ordinary n d e)
  simp only [Nat.zero_add,Nat.zero_mul,Nat.add_zero] at hl
  exact hl

/-- The packing route is also valid after any initial run of listed layers. -/
def after (k : ℕ) : Residual d j k where
  run n x h he _ := (plain hd R e).run n x h he

theorem after_correct (k : ℕ) (hr : R.Correct) : (after hd R e k).Correct :=
  fun n x h he _ => correct hd R e hr n x h he

theorem after_price (k : ℕ) (hp : R.Priced a b) :
    (after hd R e k).Priced a (198*b+e+1) :=
  fun n x h he _ => priced hd R e hp n x h he

end One
end GI.LogSquared.Listed
