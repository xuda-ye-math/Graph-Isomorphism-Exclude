module

public import Isomorphism.Controller.Geometry
public import GIMachine.Graph.Controller.Components

@[expose] public section

/-!
# Caller after connected-component preprocessing

The remaining code begins with the two row tables and both membership
matrices. Its obligations concern the actual service log and its own
work. There is no matching requirement on output witnesses or generator
lists beyond correctness and the geometric width check.
-/

namespace GI.Graph.Controller

open RAM RAM.GraphControl

variable {ctx : Interface} {A k : ℕ} {body : Block}

def OnComponents (ctx : Interface) (body : Block) (A k : ℕ) : Prop :=
  ∀ {n : ℕ} (G H : SimpleGraph (Fin n)) (r t : Rows n),
    0 < n → Presents r G → Presents t H → 0 < actualDegree r t →
    ∀ (f : StringSolver (internalDegree r t)), Compressed f →
      ∃ final work qs answer,
        Block.Eval (ctx.port f) body (tables ctx.degree r t) final work qs ∧
        Correct G H answer ∧ final.reg 1 = (Codec.answer n).put answer ∧
        qs.length ≤ pairCount G H ∧ (∀ q ∈ qs, WithinComparison G H q) ∧
        work ≤ A * (n+2)^k

theorem traversal_of_components (hd : 22 ≤ ctx.degree) (h : OnComponents ctx body A k) :
    Traversal ctx (.seq (.basic components) body) (513+A) (max 8 k) := by
  intro n G H r t hn hr ht ha hG hH f hf
  obtain ⟨final,work,qs,answer,exec,ok,output,count,shape,price⟩ :=
    h G H r t hn hr ht ha f hf
  obtain ⟨c,run,cap⟩ := components_run hd hr ht
  refine ⟨final,1+c+work,qs,answer,f,.seq (.basic run) exec,ok,output,hf,
    dominated_of_geometry hn f hG hH qs count shape, ?_⟩
  rw [add_mul]
  have pos : 0 < n+2 := by omega
  have unit : 1 ≤ (n+2)^8 := Nat.one_le_pow _ _ pos
  exact Nat.add_le_add ((by omega : 1+c ≤ 513*(n+2)^8).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_left _ _))))
    (price.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_right _ _))))

/-- The initial order scan, zero-degree decision and membership matrix
computations are fixed programs. Only the remaining comparison body is supplied. -/
def ofComponents (hd : 22 ≤ ctx.degree) (h : OnComponents ctx body A k) : Controller ctx :=
  ofTraversal (by omega) (by omega) _ (traversal_of_components hd h)

theorem ofComponents_prices (hd : 22 ≤ ctx.degree) (h : OnComponents ctx body A k) :
    (ofComponents hd h).A = 769 + A ∧ (ofComponents hd h).k = max 8 k := by
  change 256 + (513+A) = 769 + A ∧ max 3 (max 8 k) = max 8 k
  omega

end GI.Graph.Controller
