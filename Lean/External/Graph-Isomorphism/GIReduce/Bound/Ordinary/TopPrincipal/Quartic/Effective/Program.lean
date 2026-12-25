module

public import GIReduce.Query.Visit
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.List.ProdSigma

@[expose] public section

/-!
# Tensor coordinates by a scan for one nonzero matrix entry

The input contains only lists, a distinguished multi-index and the
entries of the embedded matrix units. Each step materializes a complete
vector before applying the next matrix. The only scalar operations are
addition, multiplication, division and a zero test.
-/

namespace GI.Vector.Coordinates.Decompose.Effective

inductive Op (F : Type)
  | add (x y : F)
  | mul (x y : F)
  | div (x y : F)
  | nonzero (x : F)

variable {F X R : Type} {I : X → Type}

def Reply : Op F → Type
  | .nonzero _ => Bool
  | _ => F

abbrev Plan (F : Type) := Query (Reply (F := F))

def arithmetic [Field F] [DecidableEq F] : ∀ q : Op F, Reply q
  | .add x y => x + y
  | .mul x y => x * y
  | .div x y => x / y
  | .nonzero x => decide (x ≠ 0)

structure Input (F X R : Type) (I : X → Type) where
  slots : List X
  rows : List R
  columns : List (∀ i, I i)
  anchor : ∀ i, I i
  unit : ∀ i, I i → I i → R → R → F

structure Pivot (R F : Type) where
  row : R
  col : R
  value : F

abbrev Entries (R F : Type) := List (R × F)

def dot [Zero F] (f : R → F) : Entries R F → Plan F F
  | [] => .done 0
  | (i,x) :: t =>
    .ask (.mul (f i) x) fun a =>
      (dot f t).bind fun b => .ask (.add a b) fun c => .done c

def load (xs : List R) (v : R → F) : Entries R F := xs.map fun i => (i,v i)

def lookup [Zero F] [DecidableEq R] (i : R) : Entries R F → F
  | [] => 0
  | (j,x) :: t => if i = j then x else lookup i t

def step [Zero F] (rows : List R) (M : R → R → F) (v : Entries R F) : Plan F (Entries R F) :=
  Query.visit (fun r => (dot (M r) v).bind fun a => .done (r,a)) rows

namespace Input

variable (D : Input F X R I) [Zero F] (j k : ∀ i, I i) (v : R → F)

def applySlots : List X → Plan F (Entries R F)
  | [] => .done (load D.rows v)
  | i :: t => (applySlots t).bind (step D.rows (D.unit i (j i) (k i)))

variable [DecidableEq R] [One F]

def spike (c r : R) : F := if r = c then 1 else 0

def scan : List (R × R) → Plan F (Option (Pivot R F))
  | [] => .done none
  | (r,c) :: t =>
    (D.applySlots D.anchor D.anchor (spike c) D.slots).bind fun w =>
    let a := lookup r w
    .ask (.nonzero a) fun b => match b with
      | true => .done (some ⟨r,c,a⟩)
      | false => scan t

def locate := D.scan (D.rows ×ˢ D.rows)

variable (z : Pivot R F)

def coefficient (v : R → F) (j : ∀ i, I i) : Plan F F :=
  (D.applySlots D.anchor j v D.slots).bind fun w =>
  .ask (.div (lookup z.row w) z.value) fun a => .done a

def read (v : R → F) : Plan F (Entries (∀ i, I i) F) :=
  Query.visit (fun j => (D.coefficient z v j).bind fun a => .done (j,a)) D.columns

def component (v : (∀ i, I i) → F) (r : R) : Plan F F :=
  (Query.visit (fun j => (D.applySlots j D.anchor (spike z.col) D.slots).bind fun w =>
    .done (j,lookup r w)) D.columns).bind (dot v)

def write (v : (∀ i, I i) → F) : Plan F (Entries R F) :=
  Query.visit (fun r => (D.component z v r).bind fun a => .done (r,a)) D.rows

end Input
end GI.Vector.Coordinates.Decompose.Effective
