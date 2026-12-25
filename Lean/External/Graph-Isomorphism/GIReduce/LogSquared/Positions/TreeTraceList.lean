module

public import GIReduce.LogSquared.Positions.TreeTagRecord

@[expose] public section

/-!
# Concatenate batch records in request order, including repetitions and empty lists
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open FrameTree.Levels
namespace Work
variable {α Y I : Type} {A : I → Type} (z : ∀ i, Work (A i)) (f : ∀ j, ReplyAt z j)
    (allow : I → List Y) (m : ℕ) (price : Y → ℕ)

variable (h : ∀ i, (z i).Traced (allow i) m price)

include h in
theorem trace_list (is : List I) :
    ∃ l : List (Y × List (JobAt z)), (l.map Prod.fst).Sublist (is.flatMap allow) ∧
      l.flatMap Prod.snd = is.flatMap (actual z f) ∧
      ∀ q ∈ l, squares (q.2.map (sizeAt z)) ≤ price q.1 ∧ ∀ j ∈ q.2, sizeAt z j ≤ m := by
  induction is with
  | nil => exact ⟨[],.slnil,rfl,by simp⟩
  | cons i is ih =>
    obtain ⟨a,ha,ea,ca⟩ := annotate_trace z f allow m price i (h i)
    obtain ⟨b,hb,eb,cb⟩ := ih
    refine ⟨a ++ b,?_,?_,fun q hq => (List.mem_append.mp hq).elim (ca q) (cb q)⟩
    · rw [List.map_append,List.flatMap_cons]
      exact ha.append hb
    · rw [List.flatMap_append,List.flatMap_cons,ea,eb]

include h in
theorem traced_list (p : Query A α) (is : List I) (hp : ∀ g, p.requests g = is) :
    (join z p).Traced (is.flatMap allow) m price := by
  intro g
  obtain ⟨l,hl,he,hc⟩ := trace_list z g allow m price h is
  refine ⟨l,hl,?_,hc⟩
  exact he.trans (by
    have ht := Query.requests_substitute (resolve z) g p
    rw [hp] at ht
    exact ht.symm)

end Work
end Batch

end Mixed
end GI.LogSquared.Positions
end

