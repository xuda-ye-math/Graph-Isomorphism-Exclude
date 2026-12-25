module

public import GITheory.Vector.Affine.Principal.Relation
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# Independence over a central simple algebra

With one coefficient normalized to one, taking commutators lowers
the support. Induction forces all normalized coefficients to be central,
contradicting linear independence over the coefficient field.
-/

namespace GI.Vector.Affine.Slots

open Module

variable {F A B ι : Type*} [Field F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] [Fintype ι]
    (φ : A →ₐ[F] B) (c : ι → B)

variable [IsSimpleRing A] [Algebra.IsCentral F A]

theorem supported_eq_zero (hc : ∀ i a, φ a * c i = c i * φ a)
    (hi : LinearIndependent F c) (s : Finset ι) (x : ι → A)
    (h : Supported φ c s x) : x = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_contra hn
    obtain ⟨i,hi'⟩ := Function.ne_iff.mp hn
    have hm : i ∈ s := of_not_not fun he => hi' (h.2 i he)
    obtain ⟨z,hz,h1⟩ := normalized hc h hi'
    have ht (j : ι) : z j ∈ Subalgebra.center F A := by
      rw [Subalgebra.mem_center_iff]
      intro a
      let t := (fun k => a * z k) + -(fun k => z k * a)
      have hs := (hz.left a).add (hz.right hc a).neg
      have he : Supported φ c (s.erase i) t := by
        refine ⟨hs.1,?_⟩
        intro k hk
        by_cases hk' : k = i
        · simp [t,hk',h1]
        exact hs.2 k (fun h' => hk (Finset.mem_erase.mpr ⟨hk',h'⟩))
      have hx := congrFun (ih _ (Finset.erase_ssubset hm) t he) j
      exact sub_eq_zero.mp (by simpa only [t,Pi.add_apply,Pi.neg_apply,Pi.zero_apply,
        sub_eq_add_neg] using hx)
    have he (j : ι) : ∃ v : F, algebraMap F A v = z j :=
      Algebra.mem_bot.mp (Algebra.IsCentral.out (ht j))
    choose v hv using he
    have hw : ∑ j, v j • c j = 0 := by
      have hy : ∑ j, φ (z j) * c j = 0 := hz.1
      simpa only [← hv,AlgHom.commutes,← Algebra.smul_def] using hy
    have h0 := (Fintype.linearIndependent_iff.mp hi v hw) i
    have hv' := hv i
    rw [h1,h0,map_zero] at hv'
    exact zero_ne_one hv'

theorem combine_injective (hc : ∀ i a, φ a * c i = c i * φ a)
    (hi : LinearIndependent F c) : Function.Injective (combine φ c) :=
  LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx =>
    supported_eq_zero φ c hc hi Finset.univ x ⟨hx,fun j hj => (hj (Finset.mem_univ j)).elim⟩)

theorem dimension [Module.Finite F A] [Module.Finite F B]
    (hc : ∀ i a, φ a * c i = c i * φ a) (hi : LinearIndependent F c) :
    Fintype.card ι * finrank F A ≤ finrank F B := by
  have h := LinearMap.finrank_le_finrank_of_injective (combine_injective φ c hc hi)
  rw [finrank_pi_fintype F (M := fun _ : ι => A)] at h
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using h

end GI.Vector.Affine.Slots
