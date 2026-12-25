module

public import Isomorphism.Controller.Assembly

@[expose] public section

/-!
# Actual trace bounds for the assembled caller

Only cross-graph trials occur in this implementation. In particular,
there are at most three calls per ordered pair of input vertices,
even after including preprocessing and the zero-degree branch.
-/

namespace GI.Graph.Controller

open RAM RAM.GraphControl

variable {n A k : ℕ} {ctx : Interface} {body : Block}
  {G H : SimpleGraph (Fin n)} {r t : Rows n}

theorem ofRooted_trace (hd : 31 ≤ ctx.degree) (solver : Rooted.Solves ctx body A k)
    (hr : Presents r G) (ht : Presents t H)
    {f : StringSolver (internalDegree r t)} (hf : Compressed f) :
    ∃ final work qs answer,
      Block.Eval (ctx.port f) (ofRooted hd solver).code
        (State.initial (encodeInput r t)) final work qs ∧
      Correct G H answer ∧ final.reg 1 = (Codec.answer n).put answer ∧
      qs.length ≤ 3*n^2 ∧
      (∀ q ∈ qs, q.payload.encode.length ≤ 409600*(n+2)^12 ∧
        (replyBits q (f q)).length ≤ 409600*(n+2)^12) ∧
      (encodeInput r t).length + work + (final.reg 1).length ≤ (4865+A)*(n+2)^max 8 (k+2) := by
  obtain ⟨hG,hH⟩ := (actualDegree_le_iff hr ht _).mp le_rfl
  have bound {work : ℕ} {out : Bits} {answer : Option (Equiv.Perm (Fin n))}
      (hw : work ≤ overhead n (encodeInput r t).length + (4609+A)*(n+2)^max 8 (k+2))
      (ho : out = (Codec.answer n).put answer) :
      (encodeInput r t).length + work + out.length ≤ (4865+A)*(n+2)^max 8 (k+2) := by
    have b := dispatch_cost (out := out) hr ht hw (by rw [ho]; exact output_length_le _)
    rwa [show 256+(4609+A) = 4865+A by omega,
      show max 3 (max 8 (k+2)) = max 8 (k+2) by omega] at b
  by_cases e : actualDegree r t = 0
  · obtain ⟨s,w,exec,out,cost⟩ := no_edges (i := ctx.degree) (port := ctx.port f) e
      (.seq (.basic components) (Greedy.compare body))
    exact ⟨s,w,[],_,exec,correct_identity_zero G H (e ▸ hG) (e ▸ hH),out,Nat.zero_le _,
      by simp,bound (cost.trans (Nat.le_add_right _ _)) out⟩
  have pos := Nat.pos_of_ne_zero e
  have hn : 0 < n := pos.trans_le ((actualDegree_le_iff hr ht n).mpr
    ⟨fun _ => (Set.ncard_le_card _).trans (by simp),fun _ => (Set.ncard_le_card _).trans (by simp)⟩)
  obtain ⟨s,answer,ok,out,run⟩ := Greedy.compare_run hd solver hr ht pos hf
  obtain ⟨w,qs,ev,localFee,count,shape⟩ := (Greedy.ExecutesAt.basic
    (components_run (deg := ctx.degree) (by omega) hr ht)).seq run
  obtain ⟨cost,exec,price⟩ := with_edges (i := ctx.degree) (by omega) (by omega) hr ht pos ev
  have calls : qs.length ≤ Greedy.budget r t := count.trans (by omega)
  have log := dominated_of_geometry hn f hG hH qs
    (calls.trans (Greedy.budget_reference hr ht)) shape
  refine ⟨s,cost,qs,answer,exec,ok,out,calls.trans (Greedy.budget_quadratic hr t),
    ?_,bound (price.trans (Nat.add_le_add_left (localFee.trans ?_) _)) out⟩
  · intro q hq
    have fit := log.fits _ (graphPlan_fits hf G H hG hH) q hq
    exact ⟨fit.requestBits.trans (width_bits n),(fit.replyBits_le hf).trans (width_bits n)⟩
  · have pos' : 0 < n+2 := by omega
    have unit := Nat.one_le_pow 8 (n+2) pos'
    have expand := Nat.pow_le_pow_right pos' (le_max_left 8 (k+2))
    have rest := Greedy.comparisonFee_le A k n
    rw [add_mul] at rest ⊢
    omega

end GI.Graph.Controller
