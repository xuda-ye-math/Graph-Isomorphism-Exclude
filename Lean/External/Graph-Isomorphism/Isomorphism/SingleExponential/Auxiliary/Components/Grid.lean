module

public import Isomorphism.SingleExponential.Auxiliary.Components.Frame
public import Isomorphism.SingleExponential.Auxiliary.Components.Batch
public import Isomorphism.SingleExponential.Auxiliary.Double.Root

@[expose] public section

/-!
# A whole table of translated probes

Each movement is queried at its row-major position. Cancellation of
the numbering equivalence transports the dependent replies. Restoring
the movement then gives a table on the original current subgroup.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open GI.FiniteAlgebra.Transport GI.Auxiliary.Normalization

namespace Grid

variable {m n : ℕ} {A : Fin m × Fin n → Type}
    (r : ∀ k : Fin (m*n), A (finProdFinEquiv.symm k))

def unpack (i : Fin m) (j : Fin n) : A (i,j) :=
  finProdFinEquiv.symm_apply_apply (i,j) ▸ r (finProdFinEquiv (i,j))

theorem output {B : Type} (f : ∀ k, A k → B) (i : Fin m) (j : Fin n) :
    f (i,j) (unpack r i j) =
      f (finProdFinEquiv.symm (finProdFinEquiv (i,j))) (r (finProdFinEquiv (i,j))) := by
  have e {s t} (h : s = t) (x : A s) : f t (h ▸ x) = f s x := by cases h; rfl
  exact e (finProdFinEquiv.symm_apply_apply (i,j)) _

end Grid

namespace Round

variable {w : Site} (a : Round w)

abbrev Slot := Fin (a.o.count * a.o.count)
abbrev position (k : a.Slot) := @finProdFinEquiv a.o.count a.o.count |>.symm k
abbrev Packet (k : a.o.Index × a.o.Index) := (a.frame k.1 k.2).Answer
abbrev Replies := ∀ k : a.Slot, a.Packet (a.position k)

variable (r : a.Replies)

abbrev read (i j : a.o.Index) := Grid.unpack (A := a.Packet) r i j

def localAnswer (i j : a.o.Index) :
    Output ((a.q.movement a.o i j).localSet a.q.x.val a.q.y.val) where
  answer := (a.read r i j).answer
  exact := (a.read r i j).exact.trans ((a.exact i j).trans (a.q.cell_goal a.o a.hf i j))
  short := (a.read r i j).short

def cells : a.o.Cells a.q.x.val a.q.y.val :=
  let : Finite w.j.charged.G := w.j.charged.D.finite
  a.o.collect a.q.x.val a.q.y.val (a.q.movement a.o) (a.localAnswer r)

abbrev problem := a.q.problem a.o (a.cells r)

def back (S : SmallTable.Solver) : w.x.Restriction :=
  returnTo w.x ((a.q.resolve a.o (a.cells r) a.hf S).weaken a.keeps)

variable (S : SmallTable.Solver) {c : ℕ} (hc : 2 ≤ c)

def batch : Batch (entries.ordinary w.j w.x) c where
  k := .same a.o.count a.ht
  n := a.o.count * a.o.count
  count := by
    rw [Kind.limit,← pow_two]
    exact Nat.pow_le_pow_right (by have := a.ht; omega) hc
  issue k := a.issue (a.position k).1 (a.position k).2 c
  back r := a.back r S

def instruction : (entries.ordinary w.j w.x).Instruction entries.normal c :=
  (a.batch S hc).instruction entries.normal

theorem preserves (f : entries.Steps c) {j : (entries.contract f).Job}
    (hj : j ∈ (entries.contract f).requests (entries.ordinary w.j w.x)
      (a.instruction S hc)) :
    entries.space (Contract.Job.node (entries.contract f) j).p ≤ w.j.env :=
  (a.batch S hc).preserves (entries.contract f) entries.space
    (fun k => a.space (a.position k).1 (a.position k).2) hj

end Round
end GI.RAM.Auxiliary.SingleExponential.Components
