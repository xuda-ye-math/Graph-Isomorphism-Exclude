module

public import Isomorphism.LogSquared.ReplayRAM.Intervals
public import GIReduce.Bound.LogSquared.Accounting
public import Isomorphism.LogSquared.WideRAM.Rates

@[expose] public section

/-! # The charged dispatcher and its reachable local calls -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

structure Source where
  p : Faithful.Parameters
  base : Direct (cutoff p.domains)
  expand : ∀ d, 5 ≤ d → Expansion p d
  a : ℕ
  b : ℕ
  m : ℕ
  valid : ∀ d hd, (expand d hd).Correct
  prices : ∀ d hd, (expand d hd).Priced a b m

structure Visit where
  d : ℕ
  hd : 5 ≤ d
  j : Faithful.Input d

def Visit.size (v : Visit) := v.j.degree

namespace Source

variable (A : Source)

def driver (d : ℕ) (hd : 5 ≤ d) := (A.expand d hd).driver A.base (by omega)

def answers : Wide.Wire.Responses := fun d hd j => ((A.driver d hd).solve j).answer

theorem correct (d : ℕ) (hd : 5 ≤ d) (j : Faithful.Input d) :
    j.Good (A.answers d hd j) :=
  Expansion.correct A.base j _ (by omega) (A.valid d hd)

def replies (v : Visit) : Children v.j := fun y => A.answers v.d v.hd y.val

def deck (v : Visit) := record ((A.driver v.d v.hd).step v.j) (A.replies v)

def actual (x : Deck) : Prop := ∃ v, A.deck v = x

theorem visits (v : Visit) : A.actual (A.deck v) := ⟨v,rfl⟩

theorem count (v : Visit) : (A.deck v).log.length ≤ (v.size+2)^A.m := by
  unfold deck record
  dsimp only
  rw [tape_length]
  exact ((A.prices v.d v.hd).step A.base (by have := v.hd; omega) v.j (A.replies v)).1

end Source

end GI.LogSquared.Replay
end
