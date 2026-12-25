module

public import GIMachine.Stacks.Finite

@[expose] public section

/-!
# Using a finite stack subroutine with prescribed external encodings

The two books are chosen by the caller. The bound may depend on the
input itself. No common bound on inputs of the same size is needed.
-/

noncomputable section

namespace GI.RAM.Stacks

namespace Adapter

open Turing FiniteLetters

variable {X Y : Type}

def reindex (e : X ≃ Y) (b : Book Y) : Book X :=
  ⟨b.width,e.trans b.index⟩

theorem pack_reindex (e : X ≃ Y) (b : Book Y) (x : List Y) :
    (reindex e b).pack (x.map e.symm) = b.pack x := by
  induction x with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,Book.pack_cons,Book.pack_cons,ih]
    exact congrArg (fun z => b.letter z ++ b.pack w) (e.apply_symm_apply a)

variable (U : TM2ComputableAux X Y) (a : Book X) (b : Book Y)

abbrev M := machine U.tm

def input : X ≃ (M U).Γ (M U).k₀ :=
  U.inputAlphabet.symm.trans (enter U.tm)

def output : Y ≃ (M U).Γ (M U).k₁ :=
  U.outputAlphabet.symm.trans (leave U.tm)

def fallback (k : (M U).K) : Book ((M U).Γ k) := by
  let _ := Finite.of_injective b.index b.index.injective
  let _ := Finite.of_injective U.outputAlphabet U.outputAlphabet.injective
  let _ := alphabets U.tm k
  exact Book.ofFinite _

def books : ∀ k, Book ((M U).Γ k) :=
  Function.update (Function.update (fallback U b) (M U).k₁ (reindex (output U).symm b))
    (M U).k₀ (reindex (input U).symm a)

theorem start (x : List X) :
    (books U a b (M U).k₀).pack ((x.map U.inputAlphabet.invFun).map (enter U.tm)) =
      a.pack x := by
  erw [books, Function.update_self, List.map_map]
  exact pack_reindex (input U).symm a x

theorem finish (h : U.tm.k₀ ≠ U.tm.k₁) (y : List Y) :
    (books U a b (M U).k₁).pack ((y.map U.outputAlphabet.invFun).map (leave U.tm)) =
      b.pack y := by
  have he : (M U).k₁ ≠ (M U).k₀ := h.symm
  erw [books, Function.update_of_ne he, Function.update_self, List.map_map]
  exact pack_reindex (output U).symm b y

def program := Stacks.program (M U) (books U a b)
def cost := Stacks.factor (M U) (books U a b)

variable {x : List X} {y : List Y} {n : ℕ}
  (h : U.tm.k₀ ≠ U.tm.k₁)
  (r : TM2OutputsInTime U.tm (x.map U.inputAlphabet.invFun)
      (some (y.map U.outputAlphabet.invFun)) n)

include h r in
theorem external_run :
    RunsIn (program U a b) (a.pack x) (b.pack y) (cost U a b * (n+1+x.length+y.length)) := by
  have hr := linear (M U) (books U a b) h (FiniteLetters.run U.tm r)
  rw [start,finish _ _ _ h] at hr
  erw [List.length_map,List.length_map,List.length_map,List.length_map] at hr
  exact hr

variable (P : Ports)

def block := (P.layout (M U) (books U a b)).code (M U)
def overhead := (P.layout (M U) (books U a b)).overhead (M U)

include h r in
theorem call {s : State} (hs : P.ready s) :
    RunsTo (block U a b P) (s.set P.input (a.pack x)) (s.set P.output (b.pack y))
      (overhead U a b P * (n+1)) := by
  have hr := P.run (M U) (books U a b) hs h (FiniteLetters.run U.tm r)
  rw [start,finish _ _ _ h] at hr
  exact hr

end Adapter

end GI.RAM.Stacks
