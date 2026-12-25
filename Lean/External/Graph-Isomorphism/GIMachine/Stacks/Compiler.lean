module

public import GIMachine.Stacks.Symbols

@[expose] public section

/-!
# Compiling a closed costed procedure into a bit RAM

The code depends only on the procedure and its entry point. The exponent
is inherited from the simulation on finite stack machines. Both the
external cost and a version preserving the surrounding state are given.
-/

noncomputable section

namespace GI.RAM.Stacks

namespace Compiler

open GraphIso.Cost GraphIso.TM

def wire (t : Ty) (v : t.denote) := alphabet.pack (ser t v)

theorem absorb (k c x y : ℕ) :
    (k * (c+x+y+1))^120 + 1 + 1 + x + y ≤ (k^120 + 2) * (c+x+y+1)^120 := by
  have h : (c+x+y+1) ≤ (c+x+y+1)^120 :=
    Nat.le_self_pow (by decide) _
  rw [Nat.mul_pow,Nat.add_mul]
  omega

variable {a b i o : Ty}
    (p : WfProc Signature.empty a b)
    (e : (var : Ty → Type) → var i → Prog Signature.empty (a, b) var o)

def scale := kappa (wt i) (wt o) (kP p e) (dP p e) (psize 1 (e Lv 0))

def standalone := program (model (mainProg p e)) (books (mainProg p e))

def coefficient := factor (model (mainProg p e)) (books (mainProg p e)) *
  (scale p e ^ 120 + 2)

def block (P : Ports) :=
  (P.layout (model (mainProg p e)) (books (mainProg p e))).code (model (mainProg p e))

def overhead (P : Ports) :=
  (P.layout (model (mainProg p e)) (books (mainProg p e))).overhead (model (mainProg p e)) *
    (scale p e ^ 120 + 2)

variable (he : ∀ x y, Prog.Wf true [⟨i,x,y⟩] (e Ty.denote x) (e Lv y))
  {O : Oracle Signature.empty} {x : i.denote} {v : o.denote} {tr : Trace Signature.empty}
  (hr : Runs O (p.proc Ty.denote) (e Ty.denote x) v tr)

include he hr in
theorem external_run :
    RunsIn (standalone p e) (wire i x) (wire o v)
      (coefficient p e * (tr.localCost + (ser i x).length + (ser o v).length + 1)^120) := by
  have h := linear (model (mainProg p e)) (books (mainProg p e))
    (separate _) (main_tm p e he O (x := x) (v := v) hr)
  apply h.mono
  rw [coefficient,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (absorb (scale p e) tr.localCost (ser i x).length (ser o v).length)

include he hr in
theorem internal_run (P : Ports) {s : State} (hs : P.ready s) :
    RunsTo (block p e P) (s.set P.input (wire i x)) (s.set P.output (wire o v))
      (overhead p e P * (tr.localCost + (ser i x).length + (ser o v).length + 1)^120) := by
  have h := P.run (model (mainProg p e)) (books (mainProg p e)) hs
    (separate _) (main_tm p e he O (x := x) (v := v) hr)
  apply h.mono
  rw [overhead,Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ (le_trans ?_
    (absorb (scale p e) tr.localCost (ser i x).length (ser o v).length))
  exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

end Compiler

end GI.RAM.Stacks
