module

public import GIReduce.Vector.Affine.Entries.Full

@[expose] public section

/-!
# A single local solver for all pairs of labels

All labels are conjugate. It is enough to recognize one factor and
transport each endpoint into its quotient. The chart width, recognition
listing and position requests are bounded separately.
-/

noncomputable section

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

open Equiv Tables.Label.Decode
variable {w} [DecidableEq P] {i : w.Index}

open GI.Position.BudgetTest Recognition

theorem Natural.letterCap_mono {a b : ℕ} (h : a ≤ b) : letterCap a ≤ letterCap b :=
  Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (height_mono (height_mono h)))

structure Service (a : ℕ) (w : x.Seed) [DecidableEq P] (i : w.Index) where
  chart : w.Chart i
  degree : chart.n ≤ cap d a
  listed : ℕ
  listing : listed ≤ listingBound d (Fintype.card P)
  run (v u : w.system.Component i) : chart.Reply v u
  requests (v u : w.system.Component i) : ℕ
  bound (v u : w.system.Component i) : requests v u ≤ 2 * Natural.letterCap d

variable (w i) {a : ℕ} (h : Simple.ExceptionalAut.{0} d a) (hs : N.action.Simple)
  (hn : ¬ Principal N.action x.f)

def service : Service a w i :=
  if ht : w.order i ≤ cap d a then
    ⟨w.regularChart i hs hn,ht,0,Nat.zero_le _,w.regularSolve i h hs hn ht,
      fun _ _ => 0,fun _ _ => Nat.zero_le _⟩
  else
    let t := w.recognize i (w.large_order i h (Nat.lt_of_not_ge ht))
    have hd : d ≤ cap d a := ((Nat.le_add_right _ 2).trans (Scales.mk d).degree_le_P).trans
      (Nat.le_self_pow (by omega) _)
    ⟨t.chart hs hn,t.bounded.trans hd,t.count,t.short,t.solve hs hn,t.requests hs hn,
      fun v u => (t.requests_bound hs hn v u).trans
        (Nat.mul_le_mul_left _ (Natural.letterCap_mono t.bounded))⟩

end GI.Vector.Affine.Job.Seed
