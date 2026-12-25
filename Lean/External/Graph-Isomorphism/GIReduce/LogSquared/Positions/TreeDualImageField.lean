module

public import GIReduce.LogSquared.Positions.TreeDualImageRoots

@[expose] public section

/-!
# Roots fixed by the field-size power already lie in the given finite field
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

open Polynomial
variable {F E K : Type} [Field F] [Field E] [Field K] [Fintype E]

theorem fixed_in_range (i : E →+* K) {x : K} (h : x^(Fintype.card E) = x) :
    x ∈ i.range := by
  have hn : 1 < Fintype.card E := Fintype.one_lt_card
  have hs : Splits ((X : E[X])^(Fintype.card E) - X) := by
    rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,
      natDegree_X_pow_sub_X hn,Finset.card_val,Finset.card_univ]
  apply hs.mem_range_of_isRoot (X_pow_sub_X_ne_zero hn)
  simp [IsRoot.def,h]

variable [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p] [CharP K p]

omit [Fintype E] in
theorem fixed_root (i : F →+* K) {e m : ℕ} (hm : ¬ p ∣ m) (c : Fˣ)
    {x : K} (hx : x^(p^e*m) = i c) :
    x^(Fintype.card F ^ (m.totient*m)) = x := by
  have ht := (Fact.out : p.Prime)
  have hc : (Fintype.card F).Coprime m := by
    obtain ⟨a,_,ha⟩ := FiniteField.card F p
    rw [ha]
    exact ((ht.coprime_iff_not_dvd).mpr hm).pow_left _
  have hn : x ≠ 0 := by
    intro hz
    have hp : 0 < m := Nat.pos_of_ne_zero (fun h => hm (by rw [h]; exact dvd_zero _))
    rw [hz,zero_pow (Nat.mul_pos (pow_pos ht.pos e) hp).ne'] at hx
    exact c.ne_zero (i.injective (hx.symm.trans (map_zero i).symm))
  refine root_period (p := p) (e := e) Fintype.card_pos hc hn ?_
  rw [hx,← map_pow,FiniteField.pow_card_pow]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

