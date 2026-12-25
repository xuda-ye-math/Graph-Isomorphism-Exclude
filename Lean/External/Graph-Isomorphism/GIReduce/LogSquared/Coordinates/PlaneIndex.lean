module

public import GIReduce.LogSquared.Coordinates.PlaneBatches

@[expose] public section

/-! # Random access to the scheduled batch at four times the row index -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Orthogonal GI.LogSquared.Models GI.LogSquared.Classical
open GI.FiniteAlgebra Module
namespace PlaneScan
variable {F : Type} [Field F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}

namespace Stage
variable [DecidableEq F] [Finite F] (S : Stage A)

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (l : Dual (ZMod p) F)
    (r : List (F × F)) (ρ : ProjectiveRight K (omegaGroup (quadratic A)) M)

theorem index_dim (j : ℕ) (hj : 8*j+20 ≤ S.dim) :
    20 ≤ (S.walk (4*j)).dim := by
  have := S.walk_dim (4*j) (by omega)
  omega

theorem get_batch (j : ℕ) (hj : 8*j+20 ≤ S.dim) (k : ℕ) (hk : S.dim ≤ k) :
    (S.batches l r ρ k hk)[j]? =
      some ((S.walk (4*j)).batch l r ρ (S.index_dim j hj)) := by
  induction j generalizing k S with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      have h : 20 ≤ S.dim := by omega
      rw [batches_next S l r ρ h k hk (by have := S.four_dim h; omega)]
      rfl
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h : 20 ≤ S.dim := by omega
      have := S.four_dim h
      have ht : (S.four h).dim ≤ k := by omega
      rw [batches_next S l r ρ h k hk ht,List.getElem?_cons_succ,
        ih (S.four h) (by omega) k ht]
      have e : (S.four h).walk (4*j) = S.walk (4*(j+1)) := by
        rw [four_walk,← walk_add,show 4+4*j = 4*(j+1) by omega]
      simp only [e]

theorem at_batch (k : ℕ) (hk : S.dim ≤ k) (j : Fin (S.batches l r ρ k hk).length)
    (hj : 8*j.val+20 ≤ S.dim) :
    (S.batches l r ρ k hk).get j = (S.walk (4*j.val)).batch l r ρ (S.index_dim j.val hj) := by
  have he := S.get_batch l r ρ j.val hj k hk
  rw [List.getElem?_eq_getElem j.isLt] at he
  exact Option.some.inj he

end Stage
end PlaneScan
end GI.LogSquared.Coordinates.Native
end
