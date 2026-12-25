module

public import GITheory.LogSquared.Exceptional.FoldNodes

@[expose] public section

/-!
# Nontrivial folding of E6 leaves at most four simple orbits
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

open GI.Geck RootPairing

theorem erase_two {I J : Type*} [Fintype I] {p : I → J} (hp : Function.Surjective p)
    (hn : Fintype.card I ≤ 6) (f : I ≃ I) (he : ∀ x, p (f x) = p x)
    (i k : I) (hi : f i ≠ i) (hk : f k ≠ k) (ha : k ≠ i) (hb : k ≠ f i) :
    Nat.card J ≤ 4 := by
  classical
  let s := (Finset.univ.erase i).erase k
  have hs : Function.Surjective (fun x : s => p x.val) := by
    intro y
    obtain ⟨x,rfl⟩ := hp y
    have hf : f i ∈ s := by simp [s,hb.symm,hi]
    by_cases hx : x = i
    · exact ⟨⟨_,hf⟩,(he i).trans (congrArg p hx.symm)⟩
    by_cases hx' : x = k
    · subst x
      by_cases h : f k = i
      · exact ⟨⟨_,hf⟩,(he i).trans ((congrArg p h.symm).trans (he k))⟩
      exact ⟨⟨f k,by simp [s,h,hk]⟩,he k⟩
    exact ⟨⟨x,by simp [s,hx,hx']⟩,rfl⟩
  apply (Nat.card_le_card_of_surjective _ hs).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  unfold s
  rw [Finset.card_erase_of_mem (by simp [ha]),Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]
  omega

namespace Fold
variable {ι : Type} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} [Fintype ι] {b : P.Base} (D : Diagram b)

theorem label_step (i : b.support) : label D (D.base i) = label D i := by
  apply Subtype.ext
  apply (orb_eq_iff D i (D.base i)).mpr
  exact (mem_orbit_iff D _ _).mpr ⟨1,by rw [pow_one]; rfl⟩

theorem e6_small (ha : HasCartan b (CartanMatrix.E 6)) (i : b.support) (hi : D.base i ≠ i) :
    Nat.card (labels D) ≤ 4 := by
  have hn : Fintype.card b.support ≤ 6 := by rw [Fintype.card_coe,ha.rank]
  have twin : ∀ a b : Fin 6, a ≠ b → ∃ k : Fin 6, k ≠ a ∧ k ≠ b ∧
      CartanMatrix.E 6 a k ≠ CartanMatrix.E 6 b k := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  obtain ⟨s,hs⟩ := ha
  obtain ⟨a,rfl⟩ := s.surjective i
  obtain ⟨b,hb⟩ := s.surjective (D.base (s a))
  obtain ⟨k,hk,hk',hd⟩ := twin a b (fun e => hi (hb.symm.trans (congrArg s e.symm)))
  refine erase_two (label_onto D) hn D.base (label_step D) (s a) (s k) hi ?_
    (s.injective.ne hk) (hb ▸ s.injective.ne hk')
  intro h
  have he := D.cartan (s a) (s k)
  rw [h,← hb,hs,hs] at he
  exact hd he.symm

end Fold

end GI.LogSquared.Exceptional
end

