module

public import GIReduce.LogSquared.Positions.TreePassiveRoundLeafRatio
public import GIReduce.LogSquared.Positions.TreePassiveRoundSamePlan

@[expose] public section

/-!
# Count the terminal calls made in a full frame, with multiplicities
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree GI.LogSquared.Models
variable {p ℓ t W j a b k q : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

theorem frame_ratio {E : Envelope Y} (main : CFSG) (S : Inputs p Y z E)
    (v : Instance p Y z) (h : E.Allows v) (s : 0 < v.d → S.State v) :
    LeafRatio (frameRun main S v h s).log.events := by
  induction v,h,s using frameRun.induct S with
  | case1 v h s hp D ih =>
    rw [frameRun.eq_1,dite_eq_left hp]
    obtain ⟨b,hb⟩ := (S.boundary v h hp (s hp)).extension v D
    dsimp only
    rw [Setup.exactRun_eq _ _ _ _ _ _ _ hb]
    exact D.leaf_ratio v main b _ ih
  | case2 v h s hp =>
    rw [frameRun.eq_1,dite_eq_right hp]
    exact Nat.zero_le _

def Event.terminalDims (N : Changes p Y z) : Event p Y z → List ℕ
  | .enter _ => []
  | .terminal w _ => [w.d]
  | .residual w f => (N w f).flatMap Census.dimensions

omit [Fintype Y] [DecidableEq Y] in
theorem ratio_sum (l : List (Event p Y z)) (hu : LeafRatio l)
    {A B : Changes p Y z} {H : ℕ} (hM : z.M ≤ H)
    (h : ∀ e ∈ l, (e.terminalDims A).length + 2^H * e.entries ≤
      e.leaves + 2^H * (e.dims B).length) :
    (l.flatMap (Event.terminalDims A)).length ≤ 2^H * (l.flatMap (Event.dims B)).length := by
  have he := List.sum_le_sum h
  rw [List.sum_map_add,List.sum_map_add,List.sum_map_mul_left,List.sum_map_mul_left] at he
  have hl := hu.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hM))
  rw [List.length_flatMap,List.length_flatMap]
  rw [add_comm ((l.map Event.leaves).sum)] at he
  exact Nat.le_of_add_le_add_right (he.trans (Nat.add_le_add_left hl _))

end Passive

end Mixed
end GI.LogSquared.Positions
end

