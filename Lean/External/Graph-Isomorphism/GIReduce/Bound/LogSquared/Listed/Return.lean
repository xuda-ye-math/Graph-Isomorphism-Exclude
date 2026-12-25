module

public import GIReduce.Bound.LogSquared.Listed.Threshold

@[expose] public section

/-!
# A single call at the terminal layer

The size parameter is enlarged once. Keeping the same permutation
cover throughout avoids any repeated substitution of packet lengths.
-/

set_option autoImplicit false
namespace GI.LogSquared.Listed
open GI.Faithful GI.Faithful.Layer GI.FiniteAlgebra.Transport
variable {d cap : ℕ} (t : TopQuestion d) (K : Cyclic.Block)

open GI.LogSquaredBudget (domain coefficient sum product power)
variable {k j N M a b : ℕ}

structure Start (B : Slice t.J) where
  answer : t.AtSlice B
  cost : ℕ
  calls : answer.data.visits ≤ 1
  short : ∀ a, answer.data.answer = some a → a.generators.length ≤ t.measure^108

variable (A : Residual d j k) (ok : A.Correct) (hs : SmallIndex j N t)
  (he : t.J.cyclicLifts = []) (B : Slice t.J) (h : t.J.cover.denominator ≤ B.group)
  (u : EndAt t (limit d (N^26) k) B)

def start (ok : A.Correct) (hs : SmallIndex j N t) (he : t.J.cyclicLifts = [])
    (h : t.J.cover.denominator ≤ B.group) : Start t B :=
  match u with
  | .full ht => ⟨beginAt t K B ht,0,le_rfl,fun _ => begin_short t K B ht⟩
  | .large z hw =>
    let hf := t.segment_small B h hs he
    let x := transfer t B h z hw
    let r := A.run (N^26) (t.segment B h) hf rfl x
    have hr := ok _ _ hf rfl x
    ⟨t.initial B h hr.1,r.2,Nat.zero_le _,fun _ => t.initial_length B h hr⟩

theorem start_cost (hp : A.Priced a b) :
    (start t K A B u ok hs he h).cost ≤ LogSquaredBudget a b (N^26) d := by
  cases u with
  | full => exact Nat.zero_le _
  | large z hw => exact hp _ _ (t.segment_small B h hs he) rfl (transfer t B h z hw)

def chain (t : TopQuestion d) (N k : ℕ) : t.Route (limit d (N^26) k) := Plan.build _ _

def first (ok : A.Correct) (hs : SmallIndex j N t) (he : t.J.cyclicLifts = []) :=
  let R := chain t N k
  start t K A R.last (endpoint t R) ok hs he R.ascending

def result (ok : A.Correct) (hs : SmallIndex j N t) (he : t.J.cyclicLifts = []) :=
  walk t K (t.short.trans (degree_limit d (N^26) k)) (chain t N k) (first t K A ok hs he).answer

theorem calls : (result t K A ok hs he).data.visits ≤ 1 + (chain t N k).levels :=
  (walk_visits _ _ _ _ _).trans (Nat.add_le_add_right (first t K A ok hs he).calls _)

theorem length {z} (hz : (result t K A ok hs he).data.answer = some z) :
    z.generators.length ≤ t.measure^108 :=
  walk_length _ _ _ _ _ (first t K A ok hs he).short hz

end GI.LogSquared.Listed
