module

public import GIReduce.Bound.LogSquared.Listed.FullIndex
public import GIReduce.Bound.LogSquared.Listed.Pack
public import GIReduce.Bound.LogSquared.Project

@[expose] public section

/-! # A single packed request on the original small-index promise -/

set_option autoImplicit false
namespace GI.LogSquared.Listed
open GI.Faithful GI.Faithful.Layer
variable {d N j k : ℕ}

open GI.LogSquaredBudget (sum)
namespace One

variable (hd : 5 ≤ d) (S : One d (j+6)) (e : ℕ)

def all : Project d j where
  run n x h :=
    let z := S.run (n^195) (single x hd) (packed x hd h) rfl rfl
    (read x hd z.1,z.2 + (n+2)^e)

theorem all_correct (hs : S.Correct) : (all hd S e).Correct :=
  fun _ t h => good t hd (hs _ _ (packed t hd h) rfl rfl).1

theorem all_priced {a b : ℕ} (hp : S.Priced a b) :
    (all hd S e).Priced a (198*b+e+1) := by
  intro n t h
  have hn : n^195 ≤ Bound.Monomial.eval ⟨0,195⟩ (scale d) (n+2) := by
    simpa [Bound.Monomial.eval] using Nat.pow_le_pow_left (Nat.le_add_right n 2) 195
  have hw := (hp _ _ (packed t hd h) rfl rfl).trans (nested hn)
  have hl := sum hw (Exact.ordinary n d e)
  simp only [Nat.zero_add,Nat.zero_mul,Nat.add_zero] at hl
  exact hl

end One

end GI.LogSquared.Listed
