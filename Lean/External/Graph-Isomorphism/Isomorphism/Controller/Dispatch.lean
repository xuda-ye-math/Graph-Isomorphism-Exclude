module

public import GIMachine.Graph.Controller.Dispatch
public import Isomorphism.Controller.Trace
public import Isomorphism.Controller.Witness

@[expose] public section

/-!
# Reducing the remaining caller to graphs containing at least one edge

The traversal begins after the degree scan. Only its own local steps
are charged to its polynomial. It may return any correct witness and
compare against a reference trace with any compressed generating lists.
-/

namespace GI.Graph

open RAM RAM.GraphControl

variable {ctx : Interface} {n : ℕ}

namespace Controller

/-- The remaining task on nontrivial graph pairs. The reference solver
is only a certificate for trace sizes and need not be implemented. -/
def Traversal (ctx : Interface) (body : Block) (A k : ℕ) : Prop :=
  ∀ {n : ℕ} (G H : SimpleGraph (Fin n)) (r t : Rows n),
    0 < n → Presents r G → Presents t H → 0 < actualDegree r t →
    ∀ (hG : DegreeBound G (actualDegree r t)) (hH : DegreeBound H (actualDegree r t))
      (f : StringSolver (internalDegree r t)), Compressed f →
      ∃ final work qs answer, ∃ g : StringSolver (internalDegree r t),
        Block.Eval (ctx.port f) body (start ctx.degree r t) final work qs ∧
        Correct G H answer ∧ final.reg 1 = (Codec.answer n).put answer ∧
        Compressed g ∧ Dominated qs ((graphPlan G H hG hH).requests g) ∧
        work ≤ A * (n+2)^k

def ofTraversal (h₀ : ctx.degree ≠ 0) (h₁ : ctx.degree ≠ 1)
    (body : Block) {A k : ℕ} (h : Traversal ctx body A k) : Controller ctx where
  code := dispatch ctx.degree body
  A := 256 + A
  k := max 3 k
  simulate := by
    intro n G H r t hn hr ht hG hH f hf
    by_cases hd : actualDegree r t = 0
    · obtain ⟨final, work, eval, out, price⟩ :=
        no_edges (i := ctx.degree) (port := ctx.port f) hd body
      have hg : DegreeBound G 0 := hd ▸ hG
      have hh : DegreeBound H 0 := hd ▸ hH
      have code : witnessCode G H (compareGraphs f G H hG hH) (final.reg 1) :=
        out.symm ▸ compare_witness f hG hH (correct_identity_zero G H hg hh)
      exact ⟨final,work,[],eval,code,.nil _,
        dispatch_cost hr ht (price.trans (Nat.le_add_right _ _)) code.length⟩
    · have pos := Nat.pos_of_ne_zero hd
      obtain ⟨final, work, qs, answer, g, eval, ok, out, hg, trace, price⟩ :=
        h G H r t hn hr ht pos hG hH f hf
      obtain ⟨cost, run, bound⟩ := with_edges h₀ h₁ hr ht pos eval
      have code : witnessCode G H (compareGraphs f G H hG hH) (final.reg 1) :=
        out.symm ▸ compare_witness f hG hH ok
      exact ⟨final,cost,qs,run,code,trace.trans (graphPlan_dominated f hg G H hG hH),
        dispatch_cost hr ht (bound.trans (Nat.add_le_add_left price _)) code.length⟩

end Controller

end GI.Graph
