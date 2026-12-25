module

public import GIMachine.First.Quartic.LabelStack.Trace
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Fold

@[expose] public section

/-!
# Unrolling a nested certificate to bounded sequential steps

A running tape has one task followed by a stack of suspended words.
An answer at empty stack has a different leading bit. Thus after the
last instruction the interpreter can spend its remaining fuel on
identity steps without predicting the number of live instructions.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Stack

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels

def saved : List Bits → Bits
  | [] => []
  | a :: t => pair a (saved t)

def startAt (x : Bits) (t : List Bits) : Bits := true :: pair x (saved t)

def stopped (z : Bits) : Bits := false :: z

def resume (z : Bits) : List Bits → Bits
  | [] => stopped z
  | k :: t => startAt (pair k z) t

def advance : Jump → List Bits → Bits
  | .done z, t => resume z t
  | .tail y, t => startAt y t
  | .call k y, t => startAt y (k :: t)

variable {Q : Type} {E : Step Q}

inductive Tick (E : Step Q)
  | live (x : Bits) (a : Jump) (l : List Q) (t : List Bits) (step : E x a l)
  | idle (z : Bits)

namespace Tick

def input : Tick E → Bits
  | .live x _ _ t _ => startAt x t
  | .idle z => stopped z

def output : Tick E → Bits
  | .live _ a _ t _ => advance a t
  | .idle z => stopped z

def log : Tick E → List Q
  | .live _ _ l _ _ => l
  | .idle _ => []

end Tick

def tape (z : Bits) (l : List (Tick E)) (i : ℕ) :=
  (l[i]?.map Tick.input).getD z

inductive Chain (z : Bits) (B : ℕ) : List (Tick E) → Prop
  | nil (h : z.length ≤ B) : Chain z B []
  | step {v l} (small : v.input.length ≤ B) (link : v.output = tape z l 0)
      (later : Chain z B l) : Chain z B (v :: l)

namespace Chain

variable {z : Bits} {B : ℕ} {l : List (Tick E)} (h : Chain z B l)

theorem last (le : l.length ≤ B) : tape z l B = z := by
  rw [tape,List.getElem?_eq_none le]
  rfl

include h

theorem bound (i : ℕ) : (tape z l i).length ≤ B := by
  induction h generalizing i with
  | nil small =>
    simp only [tape,List.getElem?_nil,Option.map_none,Option.getD_none]
    exact small
  | step small _ _ ih =>
    cases i with
    | zero => exact small
    | succ i => exact ih i

theorem link (j : Fin l.length) : (l.get j).output = tape z l (j.val+1) := by
  induction h with
  | nil _ => exact Fin.elim0 j
  | step _ he _ ih =>
    cases j using Fin.cases with
    | zero => exact he
    | succ i => exact ih i

end Chain

theorem enter {z : Bits} (l : List (Tick E)) (j : Fin l.length) :
    (l.get j).input = tape z l j.val := by
  rw [tape,List.getElem?_eq_getElem j.isLt]
  rfl

end GI.Quartic.TableRAM.Primitive.Labelled.Stack

