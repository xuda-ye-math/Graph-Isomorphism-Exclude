module

public import Isomorphism.First.Caller.Active.Run
public import GIMachine.First.Quartic.LabelStack.Trace

@[expose] public section

/-!
# Lifting a uniform local step to a uniform private stack

The procedure reserves fourteen register names before it invokes the
local step. A single register holds all suspended frames. The procedure
preserves the interaction port, the degree register and the caller's
lower registers, including on an empty list of requests.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack

open GI.RAM GI.RAM.First.Quartic.LabelStack GI.RAM.First.Affine.Control
open GI.RAM.First.Sweep GI.RAM.Formula

abbrev Instructions := ∀ B : Base, Step B.Request

def Effective (E : Instructions) : Prop :=
  ∀ {ι : Type 1} (B : ι → Base) (x : ι → Bits) (a : ι → Jump)
    (l : ∀ i, List (B i).Request), (∀ i, E (B i) (x i) (a i) (l i)) →
      Run B x (fun i => (a i).word) l

structure Sample (E : Instructions) where
  base : Base
  input : Bits
  action : Jump
  log : List base.Request
  step : E base input action log

theorem bank_ready {d deg : ℕ} {s : State}
    (h : (localPort deg).prepared d s) (xs : Bits) :
    (localPort (deg+14)).prepared d (First.Affine.Control.bank deg s xs) := by
  refine ⟨fun j hj => ?_,?_⟩
  · rw [First.Affine.Control.bank,State.set_other _ (show j ≠ stack deg by unfold stack; omega)]
    exact h.1 _ (by omega)
  · change (First.Affine.Control.bank deg s xs).reg 26 = _
    rw [First.Affine.Control.bank,State.set_other _ (show 26 ≠ stack deg by unfold stack; omega)]
    exact h.2

universe v

variable {ι : Type v} {B : ι → Base} {x y : ι → Bits} {l : ∀ i, List (B i).Request}
    {E : Instructions} {width steps : ℕ → ℕ}

theorem Effective.run (e : Effective E) (hw : Poly width) (hm : Poly steps)
    (certificate : ∀ i n, (B i).N ≤ n → (x i).length ≤ n →
      Trace (E (B i)) (width n) (x i) (y i) (l i) (steps n)) :
    Run B x y l := by
  obtain ⟨w,h⟩ := e (ι := Sample E) Sample.base Sample.input Sample.action Sample.log Sample.step
  refine ⟨14+w,fun deg k hk => ?_⟩
  obtain ⟨code,f,hf,step⟩ := h (deg+14) k (by omega)
  have cost : Poly (fun n => unitCost (f (n+width n)) (width n)) :=
    ((hf.comp (Poly.input.add hw)).add ((Poly.const 59).mul hw)).add (Poly.const 53)
  refine ⟨compile deg code,_,(cost.mul hm).add (Poly.const 20),?_⟩
  intro i n hn hx s hs
  refine Trace.execute (s := s) (deg := deg) (fee := f (n+width n))
    (hs.1 1 (.inl (by decide))) (hs.1 2 (.inl (by decide))) ?_ (certificate i n hn hx) ?_
  · intro u a r hu hlen xs
    exact step ⟨B i,u,a,r,hu⟩ (n+width n) (hn.trans (Nat.le_add_right ..))
      (hlen.trans (Nat.le_add_left ..)) _ (bank_ready hs xs)
  · exact hs.1 _ (.inr (by unfold stack; omega))

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack
