module

public import GITheory.Bound.SingleExponential.Scale
public import Isomorphism.First.Alternative.Direct.Entry
public import GIReduce.Table.First.Calls
public import GIReduce.Table.Question

@[expose] public section

/-!
# Prices at the graph table

The outer traversal happens once. Local work, calls and lengths of
its packets may each use the single exponential. A recursive faithful
intersection has stricter limits for the last two quantities.
-/

namespace GI.SingleExponential.Table

open GI.Bound GI.Faithful GI.Tables GI.RAM GI.Graph.FirstPlans

def limits (p : Prices) (d N : ℕ) : Query.Limits :=
  ⟨p.work.eval (workScale d) N, p.calls.eval (workScale d) N,
    p.bits.eval (workScale d) N⟩

def Metered {d : ℕ} {r : Rates} (T : Reduction r d) (p : Prices) : Prop :=
  ∀ {G : Type} [Group G] {s : ℕ} (R : Numbered d s G) (t : Tables.Input G)
    (f : ∀ q : r.Request R t, q.val.Reply),
    Query.Within (fun q => q.val.measure R) f (T.expand R t) (limits p d (t.measure R))

structure Intersections (k : ℕ) where
  program : Program
  C : ℕ
  a : ℕ
  b : ℕ
  execute : ∀ d, 5 ≤ d → ∃ g : Graph.FirstPlans.Answers d, Valid g ∧
    Block.Implements program (port (Alternative.Direct.inner k) g)
      (fun x => SingleExponentialBudget C a b x.degree d)

end GI.SingleExponential.Table
