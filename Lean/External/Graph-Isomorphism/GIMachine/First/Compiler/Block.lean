module

public import GIMachine.First.Compiler.Size
public import GIMachine.First.Compiler.Wire

@[expose] public section

/-!
# Compiling a verified cell solver inside an existing RAM computation

The two exposed ports are below the compiler's private bank. All other
low registers and the caller's memory survive each invocation.
-/

noncomputable section

namespace GI.RAM.First.Compiler

open GraphIso GraphIso.Cost GraphIso.TM

def ports (k : ℕ) : Stacks.Ports := ⟨9,10,30+k,by decide,by omega,by omega⟩

def block (C : CellSolver) (k : ℕ) := Stacks.Compiler.block base C.entry (ports k)

def overhead (C : CellSolver) (k : ℕ) := Stacks.Compiler.overhead base C.entry (ports k)

def exponent (C : CellSolver) := max C.k 4 * 120

def factor (C : CellSolver) (k : ℕ) := overhead C k * 2^120

def fee (C : CellSolver) (k : ℕ) := factor C k + 2

theorem fee_positive (C : CellSolver) (k : ℕ) : 0 < fee C k := by
  unfold fee
  omega

theorem volume_pos (p x m : ℕ) : 0 < volume p x m := by
  unfold volume
  omega

theorem scale (c a b v : ℕ) (hv : 0 < v) {t u : ℕ} (ht : t ≤ v^a) (hu : u ≤ v^b) :
    c * (t + u)^120 ≤ (c * 2^120) * v^(max a b * 120) := by
  have h₁ := ht.trans (Nat.pow_le_pow_right hv (le_max_left a b))
  have h₂ := hu.trans (Nat.pow_le_pow_right hv (le_max_right a b))
  have hl : t + u ≤ 2*v^max a b := by rw [two_mul]; exact Nat.add_le_add h₁ h₂
  have h := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hl 120)
  rwa [Nat.mul_pow,← pow_mul,← Nat.mul_assoc] at h

variable {p x : ℕ} (C : CellSolver) (k : ℕ)
  (ps : List (Window.Table p × Window.Table x)) (i j : Fin x)

theorem block_run {s : State} (hs : (ports k).ready s) :
    RunsTo (block C k)
      (s.set 9 (Window.numeral i.val ++ (Window.numeral j.val ++ Request.args ps)))
      (s.set 10 (Stacks.Compiler.wire Output (answer (transport ps i j))))
      (factor C k * volume p x ps.length ^ exponent C) := by
  obtain ⟨tr,hr,hc⟩ := C.run ps i j
  have h := Stacks.Compiler.internal_run base C.entry C.entry_wf (x := input ps i j)
    (v := answer (transport ps i j)) (tr := tr) hr (ports k) hs
  rw [input_wire] at h
  refine h.mono ?_
  rw [Nat.add_assoc tr.localCost, Nat.add_assoc tr.localCost]
  exact scale _ _ _ _ (volume_pos _ _ _) hc (io ps i j)

end GI.RAM.First.Compiler
