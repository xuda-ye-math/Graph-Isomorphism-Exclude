module

public import GITheory.LogSquared.Classical.Between

@[expose] public section

/-!
# Copies of the irreducible character module

Every nonzero realization contains a copy. If the target is itself
irreducible, the embedding is an equivalence. These assertions use
only the multiplier and do not require a group lift.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module

variable {U Z K V W : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (D : Data U Z K) (A : U → (V ≃ₗ[K] V)) (B : U → (W ≃ₗ[K] W))
    [Fintype U] [Nontrivial V] [Nontrivial W]

theorem between (ha : D.Acts A) (hb : D.Acts B) (hc : (Fintype.card U : K) ≠ 0) :
    ∃ T : V →ₗ[K] W, T ≠ 0 ∧ ∀ w x, T (A w x) = B w (T x) := by
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  obtain ⟨y,hy⟩ := exists_ne (0 : W)
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one K hx
  let T := f.smulRight y
  have hT : T x = y := by simp [T,hf]
  by_contra hn
  have hz (z : U) : average A B (T.comp (A z).toLinearMap) = 0 := by
    by_contra h
    exact hn ⟨_,h,D.intertwines A B ha hb _⟩
  have he := D.recover A B ha hb T x
  simp only [hz,LinearMap.zero_apply,Finset.sum_const_zero,hT] at he
  exact (smul_ne_zero hc hy) he.symm

theorem copy (ha : D.Acts A) (hb : D.Acts B) (hc : (Fintype.card U : K) ≠ 0)
    (hs : Simple A) :
    ∃ T : V →ₗ[K] W, Function.Injective T ∧ ∀ w x, T (A w x) = B w (T x) := by
  obtain ⟨T,hn,ht⟩ := D.between A B ha hb hc
  refine ⟨T,LinearMap.ker_eq_bot.mp ?_,ht⟩
  by_contra h
  apply hn
  apply LinearMap.ker_eq_top.mp
  apply hs _ h
  intro w x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [ht,hx,map_zero]

theorem equivalent (ha : D.Acts A) (hb : D.Acts B) (hc : (Fintype.card U : K) ≠ 0)
    (hs : Simple A) (ht : Simple B) :
    ∃ e : V ≃ₗ[K] W, ∀ w x, e (A w x) = B w (e x) := by
  obtain ⟨T,hi,he⟩ := D.copy A B ha hb hc hs
  have hn : LinearMap.range T ≠ ⊥ := by
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    intro h
    exact hx (hi (by rw [LinearMap.range_eq_bot.mp h]; rfl))
  have hsur : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    apply ht _ hn
    rintro w _ ⟨x,rfl⟩
    exact ⟨A w x,he w x⟩
  exact ⟨LinearEquiv.ofBijective T ⟨hi,hsur⟩,he⟩

end GI.LogSquared.Classical.Twist.Data
