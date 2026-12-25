module

public import GIMachine.Stacks.Compiler
public import GIReduce.Bound.Window.Length

@[expose] public section

/-!
# A fixed bit program for the full-window solver

The input and output are the serialized closed procedure values,
in the same external alphabet on every instance. The program accepts
no oracle. Its exponent and constant are independent of the degree.
-/

noncomputable section

namespace GI.RAM.Window

open GI.Faithful GI.Faithful.Window GI.Faithful.Window.Closed GI.RAM.Stacks
open GraphIso.Cost

variable (q : Task)

def start := Compiler.alphabet.pack (Closed.encode q)
def finish := Compiler.alphabet.pack (Closed.answer q)

def program := Compiler.standalone solver entry
def price := Compiler.coefficient solver entry

def routine (P : Ports) := Compiler.block solver entry P
def factor (P : Ports) := Compiler.overhead solver entry P

theorem data_bound :
    (Closed.encode q).length + (Closed.answer q).length + 1 ≤ q.setup := by
  have h₂ : (q.n+1)^2 ≤ (q.n+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₄ : (q.n+1)^4 ≤ (q.n+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₁ : 1 ≤ (q.n+1)^6 := Nat.one_le_pow _ _ (by omega)
  apply (Nat.add_le_add_right (Nat.add_le_add (encode_length q) (answer_length q)) 1).trans
  rw [Task.setup,Nat.mul_add,Nat.mul_one,Nat.mul_assoc 16 _ q.gens.length,
    Nat.mul_comm _ q.gens.length, Nat.mul_assoc 60]
  omega

theorem total {c n : ℕ} (h : n ≤ q.bound c) :
    n + (Closed.encode q).length + (Closed.answer q).length + 1 ≤ 2 * q.bound c := by
  have hb := data_bound q
  have hs : q.setup ≤ q.bound c := Nat.le_add_right _ _
  omega

theorem execution (c : ℕ) (hp : Bridge.algorithm.Priced c) :
    RunsIn program (start q) (finish q) (price * (2*q.bound c)^120) := by
  obtain ⟨tr,hr,h⟩ := Closed.execution q
  have he := Compiler.external_run solver entry entry_wf (x := input q) (v := output q)
    (tr := tr) hr
  exact he.mono (Nat.mul_le_mul_left price (Nat.pow_le_pow_left (total q (h.trans (hp q))) _))

theorem invoke (c : ℕ) (hp : Bridge.algorithm.Priced c) (P : Ports)
    {s : State} (hs : P.ready s) :
    RunsTo (routine P) (s.set P.input (start q)) (s.set P.output (finish q))
      (factor P * (2*q.bound c)^120) := by
  obtain ⟨tr,hr,h⟩ := Closed.execution q
  have he := Compiler.internal_run solver entry entry_wf (x := input q) (v := output q)
    (tr := tr) hr P hs
  exact he.mono (Nat.mul_le_mul_left (factor P)
    (Nat.pow_le_pow_left (total q (h.trans (hp q))) _))

end GI.RAM.Window
