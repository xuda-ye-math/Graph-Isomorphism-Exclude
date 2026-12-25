module

public import GIReduce.LogSquared.Positions.TreeDualImageField

@[expose] public section

/-!
# One extension of quadratic degree splits every scalar-power relation
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

open Polynomial Module
variable (F : Type) [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {E : Type} [Field E] [Algebra F E] [Finite E]

theorem splits_binomial {e m : ℕ} (hm : ¬ p ∣ m)
    (hd : finrank F E = m.totient*m) (c : Fˣ) :
    Splits ((X : E[X])^(p^e*m) - C (algebraMap F E c)) := by
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  let i := algebraMap E (AlgebraicClosure E)
  let j := i.comp (algebraMap F E)
  have := charP_of_injective_algebraMap (algebraMap F E).injective p
  have := charP_of_injective_algebraMap i.injective p
  apply Splits.of_splits_map i (IsAlgClosed.splits _)
  intro x hx
  have hr := isRoot_of_mem_roots hx
  have he : x^(p^e*m) = j c := by
    simpa [IsRoot.def,sub_eq_zero,j] using hr
  apply fixed_in_range
  rw [Module.card_eq_pow_finrank (K := F),hd]
  exact fixed_root j hm c he

include p in
theorem common_extension {n : ℕ} (hn : 0 < n) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n^2 ∧
      ∀ (K : Type) [Field K] [Algebra F K] [Finite K], finrank F K = d →
        ∀ c : Fˣ, Splits ((X : K[X])^n - C (algebraMap F K c)) := by
  obtain ⟨e,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p (Fact.out : p.Prime).ne_one
  have hp : 0 < m := Nat.pos_of_ne_zero (fun h => hm (by rw [h]; exact dvd_zero _))
  have hu : m ≤ n := he.symm ▸ Nat.le_mul_of_pos_left m (pow_pos (Fact.out : p.Prime).pos e)
  refine ⟨m.totient*m,Nat.mul_pos (Nat.totient_pos.mpr hp) hp,?_,?_⟩
  · rw [pow_two]
    exact Nat.mul_le_mul ((Nat.totient_le m).trans hu) hu
  · intro K _ _ _ hd c
    rw [he]
    exact splits_binomial F hm hd c

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

