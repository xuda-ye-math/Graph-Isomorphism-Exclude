module

public import GITheory.LogSquared.Positions.MixedJoin

@[expose] public section

/-!
# Two supported coordinates per basis element suffice to count active positions
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Mixed
open Module
variable {E V W X : Type} [Field E] [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module E W] [Fintype X] (p : X → V →ₗ[E] W)

open scoped Classical in
def touched (v : V) := Finset.univ.filter (fun x => p x v ≠ 0)

theorem sparse [FiniteDimensional E V] (s : Finset X)
    (h : ∀ x ∈ s, ∃ v, p x v ≠ 0 ∧ (touched p v).card ≤ 2) :
    s.card ≤ 2*finrank E V := by
  classical
  let S := {v : V | (touched p v).card ≤ 2}
  obtain ⟨T,ht,hsp,hi⟩ := exists_linearIndependent E S
  have := hi.finite
  let _ := Fintype.ofFinite T
  have hc : s ⊆ Finset.univ.biUnion (fun t : T => touched p t) := by
    intro x hx
    obtain ⟨v,hv,hc⟩ := h x hx
    by_contra hn
    apply hv
    have he : Submodule.span E T ≤ LinearMap.ker (p x) := by
      apply Submodule.span_le.mpr
      intro t hT
      apply LinearMap.mem_ker.mpr
      by_contra he
      exact hn (Finset.mem_biUnion.mpr ⟨⟨t,hT⟩,Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩)
    rw [hsp] at he
    exact he (Submodule.subset_span (show v ∈ S from hc))
  refine (Finset.card_le_card hc).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => 2)
    (fun t _ => show (touched p t.val).card ≤ 2 from ht t.property)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ hi.fintype_card_le_finrank

end Mixed

end GI.LogSquared.Positions
end

