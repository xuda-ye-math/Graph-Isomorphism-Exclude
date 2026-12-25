module

public import Isomorphism.Rooted.Trial

@[expose] public section

/-!
# A fixed finite block for a rooted comparison

The block performs exactly three calls per round. The number of rounds
is the order of the source component, even if the frontier becomes empty
sooner. All calculations outside the service are charged to the block.
-/

namespace GI.Graph.Rooted

open RAM Pair Search

variable {deg : ℕ}

namespace Engine

variable (E : Engine deg) (hd : 40 ≤ deg)

def body : Block :=
  .seq (.basic (.seq GraphControl.Rooted.loadMatrix E.start.code))
    (.seq E.loop (.basic E.finish.code))

theorem run {n w : ℕ} {G H : SimpleGraph (Fin n)} {a b : Fin n} {r t : Rows n}
    (hr : Presents r G) (ht : Presents t H)
    (T : Trial G H a b w (internalDegree r t) (componentSize r a)) (saved : Bits)
    {f : StringSolver (internalDegree r t)} (hf : Compressed f) :
    ∃ (result : Option (Map G H a b)) (qs : List (Request (internalDegree r t))),
      Run (channel deg hd) f E.body (entry deg r t saved a b)
        ((entry deg r t saved a b).set 0 (wire result)) (E.totalFee n) qs ∧
      (result = none ↔ ¬ Nonempty (Map G H a b)) ∧
      qs.length = 3 * componentSize r a ∧ ∀ q ∈ qs, Fits w q := by
  obtain ⟨z,qs,loopRun,count,size⟩ := E.run_loop hd T hf saved (componentSize r a)
    (Checkpoint.seed G H a b T.one) (Nat.zero_add _)
  obtain ⟨result,ok,last⟩ := E.finish_run hd T saved z
  have all := (Run.basic (E.load hd T hr ht saved)).seq (loopRun.seq (Run.basic last))
  rw [List.append_nil,List.nil_append] at all
  refine ⟨result,qs,all.mono ?_,ok,count,size⟩
  have := Nat.mul_le_mul_right (E.roundFee n+1) T.count
  unfold totalFee
  omega

theorem solves {A k : ℕ} (price : ∀ n, E.totalFee n ≤ A*(n+2)^k) :
    Solves (channel deg hd) E.body A k := by
  intro n G H r t hr ht _ a b _ hs he saved f hf
  obtain ⟨result,qs,⟨work,exec,cost⟩,ok,count,size⟩ :=
    E.run hd hr ht (Pair.trial hr ht hs he) saved hf
  exact ⟨result,work,qs,exec,ok,count.le,size,cost.trans (price n)⟩

end Engine

theorem solved (hd : 40 ≤ deg) :
    ∃ (body : Block) (A k : ℕ), Solves (channel deg hd) body A k := by
  let E := engine hd
  obtain ⟨A,k,h⟩ := E.totalFee_bound
  exact ⟨E.body,A,k,E.solves hd h⟩

end GI.Graph.Rooted
