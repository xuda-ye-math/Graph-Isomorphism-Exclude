module

public import GIReduce.LogSquared.Positions.TreePassiveExpanded

@[expose] public section

/-!
# Retain the actual batch of each issued job through the dependent query substitution
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Batch Batch.Work FrameTree.Levels
variable {U J Z : Type} {L : J → Type} (z : ∀ j, Work (L j)) (f : ∀ j, ReplyAt z j)
    (allow : J → List Z) (m : ℕ) (price : Z → ℕ) (key : Z → J)
    (tagged : ∀ j, ∀ q ∈ allow j, key q = j)
    (tr : ∀ j, (z j).Traced (allow j) m price)

def Routed (l : List (Z × List (JobAt z))) :=
  ∀ q ∈ l, squares (q.2.map (sizeAt z)) ≤ price q.1 ∧
    ∀ j ∈ q.2, sizeAt z j ≤ m ∧ j.1 = key q.1

include tagged tr in
theorem route_list (js : List J) :
    ∃ l : List (Z × List (JobAt z)), (l.map Prod.fst).Sublist (js.flatMap allow) ∧
      l.flatMap Prod.snd = js.flatMap (actual z f) ∧ Routed z m price key l := by
  induction js with
  | nil => exact ⟨[],.slnil,rfl,by simp [Routed]⟩
  | cons i is ih =>
    obtain ⟨a,ha,ea,ca⟩ := annotate_trace z f allow m price i (tr i)
    obtain ⟨b,hb,eb,cb⟩ := ih
    refine ⟨a ++ b,?_,?_,?_⟩
    · rw [List.map_append,List.flatMap_cons]
      exact ha.append hb
    · rw [List.flatMap_append,List.flatMap_cons,ea,eb]
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · refine ⟨(ca q hq).1,fun j hj => ⟨(ca q hq).2 j hj,?_⟩⟩
      have hm : j ∈ a.flatMap Prod.snd := List.mem_flatMap.mpr ⟨q,hq,hj⟩
      rw [ea,actual_eq] at hm
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hm
      exact (tagged i _ (ha.subset (List.mem_map_of_mem hq))).symm
    · exact cb q hq

include tagged tr in
theorem route (p : Query L U) (js : List J) (hp : ∀ g, p.requests g = js) :
    ∃ l : List (Z × List (JobAt z)), (l.map Prod.fst).Sublist (js.flatMap allow) ∧
      l.flatMap Prod.snd = (Work.join z p).plan.requests f ∧ Routed z m price key l := by
  obtain ⟨l,hl,he,hc⟩ := route_list z f allow m price key tagged tr js
  refine ⟨l,hl,?_,hc⟩
  have ht := Query.requests_substitute (resolve z) f p
  rw [hp] at ht
  exact he.trans ht.symm

end Passive

end Mixed
end GI.LogSquared.Positions
end

