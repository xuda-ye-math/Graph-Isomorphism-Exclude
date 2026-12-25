module

public import GIReduce.LogSquared.Positions.TreeRowRecord

@[expose] public section

/-!
# Substitution assigns each actual job to a scheduled occurrence
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open FrameTree.Levels

namespace Work
variable {α Y I : Type} {A : I → Type} (z : ∀ i, Work (A i))
    (p : Query A α) (key : I → Y) {allowed : List Y} {m : ℕ} {price : Y → ℕ}

theorem traced_join (ho : ∀ f, ((p.requests f).map key).Sublist allowed)
    (h : ∀ i, (z i).Priced m (price (key i))) :
    (join z p).Traced allowed m price := by
  intro service
  let f := Query.induced (resolve z) service
  let l := p.requests f
  let entry := fun i => (key i,actual z service i)
  refine ⟨l.map entry,?_,?_,?_⟩
  · erw [List.map_map]
    exact ho f
  · erw [List.flatMap_map]
    exact (Query.requests_substitute (resolve z) service p).symm
  · intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact actual_cost m z service i (h i)

theorem trace_price (w : Work α) (ht : w.Traced allowed m price)
    (f : ∀ j, w.Reply j) :
    squares (w.dims f) ≤ (allowed.map price).sum ∧
      ∀ j ∈ w.plan.requests f, w.dim j ≤ m := by
  obtain ⟨l,hl,he,hc⟩ := ht f
  rw [dims,← he]
  constructor
  · apply le_trans _ ((hl.map price).sum_le_sum (fun _ _ => Nat.zero_le _))
    clear he hl
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      rw [List.flatMap_cons,List.map_cons,List.map_cons,List.sum_cons]
      simp only [squares,List.map_append,List.sum_append]
      exact Nat.add_le_add (hc a List.mem_cons_self).1
        (ih (fun b hb => hc b (List.mem_cons_of_mem _ hb)))
  · intro j hj
    obtain ⟨a,ha,hj⟩ := List.mem_flatMap.mp hj
    exact (hc a ha).2 j hj

end Work
end Batch

end Mixed
end GI.LogSquared.Positions
end

