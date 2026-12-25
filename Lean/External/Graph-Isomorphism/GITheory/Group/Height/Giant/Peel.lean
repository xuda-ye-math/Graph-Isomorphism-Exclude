module

public import GITheory.Group.Height.Outer.Giant

@[expose] public section

/-!
# Peeling the kernel of the selected lift

At most one central removal occurs between noncentral removals. The
auxiliary bound for a centerless lift keeps this extra step out of
the estimate in every recursive call.
-/

namespace GI.Height.Giant

open Subgroup ChiefStep

variable {G : Type} [Group G] [Finite G] {A B E : Subgroup G} [A.Normal] [B.Normal]
    {t : ℕ}

omit [Finite G] [A.Normal] in
theorem derived_step [E.Normal] (he : E ≤ A) (hc : IsMulCommutative E) {q : ℕ}
    (hd : Subgroup.derivedSeries (sectionGroup E A) q = ⊥) : Subgroup.derivedSeries A (q+1) = ⊥ := by
  let p := (QuotientGroup.mk' E).subgroupMap A
  have h := Subgroup.map_derivedSeries_le_derivedSeries p q
  rw [hd,le_bot_iff,Subgroup.map_eq_bot_iff] at h
  rw [Subgroup.derivedSeries_succ,commutator_eq_bot_iff_le_centralizer]
  intro x hx
  apply mem_centralizer_iff.mpr
  intro y hy
  let e := intervalKernel he
  have hh := isMulCommutative_iff.mp hc (e ⟨y,h hy⟩) (e ⟨x,h hx⟩)
  rw [← map_mul,← map_mul] at hh
  exact congrArg Subtype.val (e.injective hh)

namespace Chosen

variable (main : CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)

include main estimates

theorem step (h : Chosen t A B) (ht : cutoff ≤ t) (ha : volume A ≤ t) (hne : A ≠ ⊥) :
    ∃ E : Subgroup G, ∃ _ : E.Normal, E ≤ A ∧ E ≠ ⊥ ∧ IsMulCommutative E ∧
      (E = Large.central B ∨ volume (sectionGroup A B) ≤ 4*volume E^2) := by
  have := h.simple
  have := h.perfect
  by_cases hc : Large.central B = ⊥
  · obtain ⟨E,_,he,hm⟩ := exists_minimalNormal A hne
    have hh : ¬ E ≤ Large.central B := by
      rw [hc,le_bot_iff]
      exact hm.nontrivial
    exact ⟨E,inferInstance,he,hm.nontrivial,h.abelian_of_estimates main estimates ht ha hm he hh,
      Or.inr (h.toLift.size hh he)⟩
  exact ⟨Large.central B,inferInstance,h.toLift.center_le,hc,Large.central_commutative B,Or.inl rfl⟩

theorem peel {G : Type} [Group G] [Finite G] {A B : Subgroup G} [A.Normal] [B.Normal]
    (h : Chosen t A B) (ht : cutoff ≤ t) (ha : volume A ≤ t) :
    ∃ q : ℕ, Subgroup.derivedSeries A q = ⊥ ∧ Steps (volume (sectionGroup A B)) (volume A) q ∧
      (Large.central B = ⊥ → q*(volume (sectionGroup A B)).sqrt ≤ 4*volume A) := by
  by_cases hne : A = ⊥
  · have : Subsingleton A := by rw [hne]; infer_instance
    exact ⟨0,Subsingleton.elim _ _,by simp [Steps]⟩
  obtain ⟨E,_,he,hn,hc,hcase⟩ := h.step main estimates ht ha hne
  have : Nontrivial E := E.nontrivial_iff_ne_bot.mpr hn
  have hp := volume.pos E
  have heq := volume.interval he
  have := section_normal (B := E) (U := A)
  have := section_normal (B := E) (U := B)
  obtain ⟨q,hd,hq,hq'⟩ := peel (h.quotient he) ht (by omega)
  have hi := volume.congr (Lift.quotientEquiv (B := B) he)
  rw [hi] at hq hq'
  refine ⟨q+1,derived_step he hc hd,?_⟩
  unfold Steps at hq ⊢
  rw [Nat.succ_mul]
  rcases hcase with hz|hs
  · have := h.perfect
    have hc' : Large.central (sectionGroup E B) = ⊥ := by
      subst E
      exact h.toLift.no_consecutive
    specialize hq' hc'
    exact ⟨by omega,fun h => (hn (hz.trans h)).elim⟩
  have hb : (volume (sectionGroup A B)).sqrt ≤ 2*volume E := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact (Nat.le_sqrt'.mp le_rfl).trans hs
  exact ⟨by omega,fun _ => by omega⟩
termination_by volume A
decreasing_by omega

end Chosen
end GI.Height.Giant


