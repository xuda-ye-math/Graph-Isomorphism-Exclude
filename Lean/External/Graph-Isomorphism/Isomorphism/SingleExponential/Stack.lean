module

public import Isomorphism.First.Enumeration.Large.Stack
public import Isomorphism.SingleExponential.Intersections
public import Isomorphism.SingleExponential.Overhead
public import GIReduce.Bound.SingleExponential.Exact.Passes

@[expose] public section

/-!
# Single-exponential execution of the faithful stack

The syntax and the interval compiler are those of the existing
synchronous implementation. Only the proof for the reached dialogue
changes. The estimated step cost includes the saved stack and the
actual direct calls at the leaves and on failed proposals.
-/

noncomputable section
namespace GI.SingleExponential.Large

open GI.RAM GI.Graph.FirstPlans
open GI.Graph.FirstPlans.Alternative.Direct (inner)
open GI.Enumeration (Expansion)
open GI.Enumeration.Large (Algorithm program)

variable {k : ℕ} {p : Faithful.Parameters} {S : ∀ d, 5 ≤ d → Expansion p d}
variable (E : Algorithm k S) (e : ℕ)
variable (correct : ∀ d hd, (S d hd).Correct) (priced : ∀ d hd, Expansion.Priced (S d hd))

include correct priced in
theorem execute (d : ℕ) (hd : 5 ≤ d) :
    let K := E.stack e
    let t := K.k + 1 + 8*p.branch
    ∃ g : Graph.FirstPlans.Answers d, Valid g ∧ Block.Implements K.program (port (inner k) g)
      (fun x => SingleExponentialBudget ((K.A + 11) * 3^t) ((power p e + 1) * t)
        ((p.b + 1) * t) x.degree d) := by
  intro K t
  refine ⟨fun x => (((S d hd).driver e hd).solve x).answer,
    (S d hd).correct e hd (correct d hd), ?_⟩
  rintro x s _ ⟨hs, hw, rfl⟩
  have run := K.execute (fun d hd => (S d hd).correct e hd (correct d hd))
    (fun d hd => Expansion.stack (S d hd) e hd (priced d hd)) d hd x s hs hw
  rw [Nat.zero_add] at run
  exact run.mono (SingleExponentialBudget.overhead (K.A + 11) t
    (Expansion.cost (S d hd) e hd (priced d hd) x))

/-- The degree-independent service ready to link into the table caller. -/
def intersections (correct : ∀ d hd, (S d hd).Correct) (priced : ∀ d hd, Expansion.Priced (S d hd)) :
    Table.Intersections k :=
  let K := E.stack e
  let t := K.k + 1 + 8*p.branch
  { program := program k E.code
    C := (K.A + 11) * 3^t
    a := (power p e + 1) * t
    b := (p.b + 1) * t
    execute := execute E e correct priced }

end GI.SingleExponential.Large
