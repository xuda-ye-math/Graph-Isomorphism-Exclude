module

public import GIReduce.LogSquared.Positions.TreeSeed

@[expose] public section

/-!
# Covering all small supports while keeping the original threshold fixed
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace FrameTree
variable {I : Type} [DecidableEq I] (u : I → ℕ)

open GI.Tables
variable (J : Finset I) (M t : ℕ)

def batches :=
  (Subset.choices J.toList (4*t)).map (fun B => pivot u J M ∪ B)

theorem listed (B : Finset I) :
    B ∈ batches u J M t ↔ ∃ S ⊆ J, S.card ≤ 4*t ∧ pivot u J M ∪ S = B := by
  simp only [batches,List.mem_map,Subset.choices_iff,Finset.mem_toList,Finset.subset_iff,and_assoc]

theorem covers {S : Finset I} (h : S ⊆ J) (hc : S.card ≤ 4*t) :
    ∃ B ∈ batches u J M t, S ⊆ B :=
  ⟨_,(listed u J M t _).mpr ⟨S,h,hc,rfl⟩,Finset.subset_union_right⟩

theorem count {r : ℕ} (h : J.card + 1 ≤ 2^r) :
    (batches u J M t).length ≤ 2^(4*r*t) := by
  rw [batches,List.length_map]
  refine (Subset.choices_length _ _).trans ?_
  rw [Finset.length_toList,show 4*r*t = r*(4*t) by ring,pow_mul 2 r]
  exact Nat.pow_le_pow_left h _

theorem bounds {e : ℕ} (he : 2*e ≤ M) (hu : ∀ i ∈ J, u i ≤ e)
    (ha : M < ∑ i ∈ J, u i) {B : Finset I} (hb : B ∈ batches u J M t) :
    B ⊆ J ∧ M ≤ 2 * ∑ i ∈ B, u i ∧ (∑ i ∈ B, u i) ≤ M + 4*t*e := by
  obtain ⟨S,hs,hc,rfl⟩ := (listed u J M t B).mp hb
  obtain ⟨hp,hlo,hhi⟩ := pivot_bounds u J M
    (fun i hi => (Nat.mul_le_mul_left 2 (hu i hi)).trans he) ha
  have hS : ∑ i ∈ S, u i ≤ 4*t*e := by
    have h := Finset.sum_le_sum (s := S) (fun i hi => hu i (hs hi))
    rw [Finset.sum_const,smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right e hc)
  refine ⟨Finset.union_subset hp hs,hlo.trans (Nat.mul_le_mul_left 2
    (Finset.sum_le_sum_of_subset Finset.subset_union_left)),?_⟩
  have hx : (∑ i ∈ pivot u J M ∪ S, u i) + (∑ i ∈ pivot u J M ∩ S, u i) =
      (∑ i ∈ pivot u J M, u i) + ∑ i ∈ S, u i := Finset.sum_union_inter
  omega

def depth (J : Finset I) (M : ℕ) := (2 * ∑ i ∈ J, u i)/M

theorem drop {B : Finset I} (hM : 0 < M) (hb : B ⊆ J)
    (hh : M ≤ 2 * ∑ i ∈ B, u i) :
    depth u (J \ B) M + 1 ≤ depth u J M := by
  unfold depth
  rw [Nat.le_div_iff_mul_le hM,Nat.succ_mul]
  have hd := Nat.div_mul_le_self (2 * ∑ i ∈ J \ B, u i) M
  have hs := Finset.sum_sdiff hb (f := u)
  omega

end FrameTree

end Mixed
end GI.LogSquared.Positions
end

