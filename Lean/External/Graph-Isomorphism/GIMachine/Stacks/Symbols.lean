module

public import GIMachine.Stacks.External
public import GraphIso.TM.Main

@[expose] public section

/-!
# Symbol codes for closed procedures

Every procedure uses the same seventeen external symbols. The return
alphabet depends on the program and is private to the simulation.
-/

noncomputable section

namespace GI.RAM.Stacks

namespace Compiler

open GraphIso.Cost GraphIso.TM

def code : Sym → Fin 17
  | .bit false => 0
  | .bit true => 1
  | .nd => 2
  | .tag .unit => 3
  | .tag .ff => 4
  | .tag .tt => 5
  | .tag .nat => 6
  | .tag .pair => 7
  | .tag .none => 8
  | .tag .some => 9
  | .tag .nil => 10
  | .tag .cons => 11
  | .tag .arr => 12
  | .mk i => ⟨13+i.val,by omega⟩

def symbol (i : Fin 17) : Sym :=
  match i.val with
  | 0 => .bit false
  | 1 => .bit true
  | 2 => .nd
  | 3 => .tag .unit
  | 4 => .tag .ff
  | 5 => .tag .tt
  | 6 => .tag .nat
  | 7 => .tag .pair
  | 8 => .tag .none
  | 9 => .tag .some
  | 10 => .tag .nil
  | 11 => .tag .cons
  | 12 => .tag .arr
  | n+13 => .mk ⟨n%4, Nat.mod_lt _ (by decide)⟩

theorem decode_code : ∀ a, symbol (code a) = a := by
  intro a
  cases a with
  | bit b => cases b <;> rfl
  | tag t => cases t <;> rfl
  | nd => rfl
  | mk i => revert i; decide

theorem code_decode : ∀ i, code (symbol i) = i := by decide

def alphabet : Book Sym := ⟨17,⟨code,symbol,decode_code,code_decode⟩⟩

theorem size (x : List Sym) : (alphabet.pack x).length ≤ 17 * x.length :=
  alphabet.limit x

abbrev Source := GraphIso.TM.Program Stk Sym Rg Bool

def books (src : Source) : ∀ k, Book (MΓ src k)
  | none => Book.ofFinite (Label src)
  | some _ => alphabet

abbrev model (src : Source) := toFinTM2 src .inp .out

theorem separate (src : Source) : (model src).k₀ ≠ (model src).k₁ := by
  change some Stk.inp ≠ some Stk.out
  decide

end Compiler

end GI.RAM.Stacks
