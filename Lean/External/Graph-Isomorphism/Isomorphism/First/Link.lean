module

public import Isomorphism.First.Simulation
public import Isomorphism.First.Accounting
public import GIReduce.Table.First.Calls

@[expose] public section

/-!
# The caller and the faithful intersection program

The caller performs the local table operations, including the numbered
intersection setup and return maps. Its estimate excludes every invoked
instruction. A separate fixed program reads a compact intersection,
writes an encoded coset and restores all other registers and memory.
-/

namespace GI.Graph.FirstPlans

open GI.RAM GI.Faithful GI.Tables

abbrev Answers (d : ℕ) := ∀ x : Faithful.Input d, x.Reply

def Valid {d : ℕ} (g : Answers d) : Prop :=
  ∀ x : Faithful.Input d, x.Good (g x)

def port (inner : Interface) {d : ℕ} (g : Answers d) (x : Faithful.Input d)
    (s t : State) : Prop :=
  inner.prepared d s ∧ s.reg inner.slot = x.payload.encode ∧
    t = s.set inner.slot (x.encodeReply (g x))

/-- The caller depends only on the table reductions, including their
choice of local operations. All oracle interactions use one call port. -/
structure Caller (ctx inner : Interface) {r : Rates} (T : ∀ d, 5 ≤ d → Reduction r d) where
  code : Block
  A : ℕ
  k : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
      (g : Answers d), Valid g →
    let D := w.firstPlan h hf (T d hd)
    ∃ xs : w.Items, xs.Perm (w.ambient (D.run g)) ∧
      ∀ s, ctx.prepared d s → s.reg ctx.slot = w.encode →
        ∃ n, Block.Eval (port inner g) code s (s.set ctx.slot (w.output xs)) n (D.requests g) ∧
          n ≤ A * (w.encode.length + 2 + d + D.localCost g)^k

/-- Service fees are polynomial in the degree, parameter and charged
intersection work. Compactness bounds all four input lists by the
degree squared. No graph data is passed through the call port. -/
structure Intersections (inner : Interface) {p : Parameters}
    (S : ∀ d, 5 ≤ d → Services p d) where
  program : Program
  C : ℕ
  b : ℕ
  execute : ∀ d (hd : 5 ≤ d), ∃ g : Answers d, Valid g ∧
    Block.Implements program (port inner g)
      (fee (fun x : Faithful.Input d => x.degree) (fun x => ((S d hd).solve x).tree.cost) d C b)

variable {ctx inner : Interface}

/-- The linked code is one ordinary bit program. Every service occurrence
is accounted for by the actual trace, including repeated requests. -/
def link (M : FirstPlans) (caller : Caller ctx inner M.tables)
    (sub : Intersections inner M.services) : Simulation ctx M where
  program := caller.code.link sub.program
  A := caller.A + sub.C
  k := max caller.k (sub.b + 1)
  run := by
    intro d hd w h hf
    obtain ⟨g,hg,impl⟩ := sub.execute d hd
    obtain ⟨xs,perm,run⟩ := caller.run d hd w h hf g hg
    refine ⟨w.inducedFirst h hf g M.rates, xs,
      w.firstPlan_trace h hf (M.tables d hd) g hg perm, ?_⟩
    intro s hs hw
    obtain ⟨n,eval,bnd⟩ := run s hs hw
    obtain ⟨m,exec,price⟩ := eval.realize impl
    refine ⟨m,exec,price.trans ?_⟩
    rw [charge, ← w.firstPlan_charge h hf (M.tables d hd) (M.services d hd) g]
    exact linked_cost _ _ _ _ _ _ _ _ _ _ _ (w.firstPlan_degree h hf (M.tables d hd) g) bnd

end GI.Graph.FirstPlans
