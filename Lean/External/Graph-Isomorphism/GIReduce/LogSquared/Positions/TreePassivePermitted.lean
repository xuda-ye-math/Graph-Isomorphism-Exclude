module

public import GIReduce.LogSquared.Positions.TreePassiveAllJobs

@[expose] public section

/-!
# Recursive calls carry a dimension bound and strictly smaller depth
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open FrameTree
variable {I S J K : Type} [Fintype I] [DecidableEq I] (omitSet : J → Finset I)
    (dim : J → ℕ) (d : ℕ) (u : I → ℕ) (M : ℕ)

def Permitted : S ⊕ J ⊕ K → Prop
  | .inl _ => True
  | .inr (.inl j) => dim j ≤ d ∧ depth (rest (omitSet j) u) Finset.univ M <
      depth u Finset.univ M
  | .inr (.inr _) => True

abbrev permittedDec : DecidablePred (Permitted (S := S) (K := K) omitSet dim d u M) := by
  rintro (_ | (_ | _)) <;> simp only [Permitted] <;> infer_instance

theorem issued (ls : List S) (cs : List J) (rs : List K)
    (hc : ∀ j ∈ cs, dim j ≤ d ∧ depth u (Finset.univ \ omitSet j) M < depth u Finset.univ M) :
    ∀ z ∈ ls.map Sum.inl ++ cs.map (Sum.inr ∘ Sum.inl) ++ rs.map (Sum.inr ∘ Sum.inr),
      Permitted omitSet dim d u M z := by
  intro z hz
  simp only [List.mem_append,List.mem_map] at hz
  rcases hz with ((⟨j,_,rfl⟩ | ⟨j,hj,rfl⟩) | ⟨j,_,rfl⟩)
  · trivial
  · simp only [Function.comp_apply,Permitted,rest_depth]
    exact hc j hj
  · trivial

end Passive

end Mixed
end GI.LogSquared.Positions
end

