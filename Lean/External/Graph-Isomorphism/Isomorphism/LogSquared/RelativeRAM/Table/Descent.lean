module

public import Isomorphism.LogSquared.RelativeRAM.Table.Board

@[expose] public section

/-! # Bounded descent and exact order of all stage scripts -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

section
variable {B A : Type} (step : B → B) (size : B → ℕ) (event trace : B → List A)

theorem descent (decrease : ∀ x, 2 ≤ size x → size (step x) < size x)
    (fixed : ∀ x, ¬2 ≤ size x → step x = x)
    (n : ℕ) (x : B) (h : size x ≤ n) : ¬2 ≤ size (step^[n] x) := by
  induction n generalizing x with
  | zero =>
    show ¬2 ≤ size x
    omega
  | succ n ih =>
    by_cases hx : 2 ≤ size x
    · rw [Function.iterate_succ_apply]
      apply ih
      have hd := decrease x hx
      omega
    · rwa [Function.iterate_fixed (fixed x hx)]

theorem emit_prefix (split : ∀ x, trace x = event x ++ trace (step x))
    (n : ℕ) (x : B) : trace x =
      (List.finRange n).flatMap (fun i => event (step^[i.val] x)) ++ trace (step^[n] x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.append_assoc]
    exact (split x).trans (congrArg (fun t => event x ++ t) (ih (step x)))

end

namespace Atlas.Board

variable {x : Atlas} {z : x.Task} (b : x.Board z) (main : GI.CFSG) (r : Rates)

def rise (h : 2 ≤ b.n) : x.Board z where
  n := b.arity h
  action := b.upper h
  cell := x.X.output (b.stage main r h)
  positive := b.top h
  bounded := (b.parent h).parent_count.trans b.bounded
  transitive := b.orbit h
  invariant := Row.parent_fixed (b.parent h) b.invariant
  legal := by
    let p := b.parent h
    have ht := VisibleTable.pair_trace x.E x.h x.fee x.X.f x.entry main z.he r z.hd x.hk b.invariant
      p (b.primitive h) (b.bounded.trans z.bound) b.cell x.env .work
    have e := Series.matrix_exact x.X.f (b.pair main r h) (p.table (entries b.cell))
      (fun i j => (ht i j).2.2 b.legal) (fun q _ => x.good q)
    change x.self.Legal (b.upper h) ((b.stage main r h).run x.X.f)
    unfold Fiber.Legal Row.Rows stage
    erw [e]
    exact ⟨p.compatible b.legal.1,b.legal.2.layer p b.invariant⟩

def next := if h : 2 ≤ b.n then b.rise main r h else b
def events : Script := if h : 2 ≤ b.n then x.X.log (b.stage main r h) else []

theorem drops (h : 2 ≤ b.n) : (b.next main r).n < b.n := by
  rw [next,dite_eq_left h]
  exact Least.decrease _ _ h

theorem fixed (h : ¬2 ≤ b.n) : b.next main r = b := by rw [next,dite_eq_right h]

theorem trace :
    x.X.log (b.solve main r) = b.events main r ++ x.X.log ((b.next main r).solve main r) := by
  by_cases h : 2 ≤ b.n
  · rw [events,next,dite_eq_left h,dite_eq_left h,b.step main r h,Sweep.Port.log_bind]
    rfl
  rw [events,dite_eq_right h,b.fixed main r h,List.nil_append]

theorem value :
    x.X.output (b.solve main r) = x.X.output ((b.next main r).solve main r) := by
  by_cases h : 2 ≤ b.n
  · rw [next,dite_eq_left h,b.step main r h,Sweep.Port.output,Query.run_bind]
    rfl
  rw [b.fixed main r h]

end Atlas.Board

end GI.LogSquared.Wide.Wire.RelativeRun
end
