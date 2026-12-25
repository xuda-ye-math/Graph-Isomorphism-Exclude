module

public import Isomorphism.First.Quartic.Large.Stack
public import GIReduce.Bound.Quartic.Driver.Actual

@[expose] public section

/-!
# The two-pass intersection service

The source only implements the structural expansion. The guard, local
solver, recursive calls and stack code are supplied by the compiler.
The exact reply theorem identifies the packet written by the machine
with the chosen answer of the charged solver.
-/

noncomputable section

namespace GI.Quartic.Large

open GI.RAM GI.Graph.FirstPlans
open GI.Graph.FirstPlans.Alternative.Direct (inner)

variable {k : ℕ} {p : Faithful.Parameters} (S : ∀ d, 5 ≤ d → Services p d)

def structural (d : ℕ) (hd : 5 ≤ d) : Expansion p d :=
  ((S d hd).passes hd).expansion hd

variable (E : Algorithm k (structural S)) (e : ℕ)
    (correct : ∀ d hd, (S d hd).Correct) (priced : ∀ d hd, (S d hd).Priced)

def intersections : Table.Intersections k :=
  E.intersections e (fun d hd => (S d hd).expansion_correct hd (correct d hd))
    (fun d hd => (S d hd).expansion_priced hd (correct d hd).projection (priced d hd))

theorem exact_reply (d : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d)
    (s : State) (hs : (inner k).prepared d s) (hw : s.reg 0 = x.payload.encode) :
    let I := intersections S E e correct priced
    let z := (S d hd).solve hd e x
    RunsTo I.program s (s.set 0 (x.encodeReply z.answer))
      (QuarticBudget I.C I.a I.b x.degree d) := by
  have run := (E.stack e).execute (fun d hd => (S d hd).correct hd e (correct d hd))
    (fun d hd => (structural S d hd).stack e hd
      ((S d hd).expansion_priced hd (correct d hd).projection (priced d hd))) d hd x s hs hw
  rw [Nat.zero_add] at run
  exact run.mono (QuarticBudget.overhead ((E.stack e).A + 11)
    ((E.stack e).k + 1 + 8*p.branch)
    ((S d hd).cost hd e (correct d hd).projection (priced d hd) x))

end GI.Quartic.Large
