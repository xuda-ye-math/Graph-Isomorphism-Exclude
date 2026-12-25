module

public import GITheory.LogSquared.Classical.Inductive

@[expose] public section

/-!
# Checking the full parameter form before choosing a character

All equations of an orthogonal splitting are additive equations
over the defining field. They work simultaneously for every character
that detects the specified commutator.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Multiplicative

variable {G H L : Type*} [Group G] [Group H] [Group L]
    {U Z B : Type} [AddCommGroup U] [AddCommGroup Z] [AddCommGroup B]
    {κ : L →* H} (ι : H →* G) (P : Parameters κ U Z) (i : U →+ B)
    (δ : G → (B ≃+ B))

structure AmbientForm where
  c : B →+ B →+ Z
  hit : ∀ b : B, b ≠ 0 → ∃ v, ofAdd (c v b - c b v) = P.test
  invariant : ∀ g x y, c (δ g x) (δ g y) = c x y
  on_small : ∀ u v, c (i u) (i v) = P.c u v
  agree : ∀ l u, δ (ι (κ l)) (i u) = i (P.shift l u)
  decompose : ∀ z, ∃ u w, z = i u + w ∧ (∀ l, δ (ι (κ l)) w = w) ∧
    ∀ v, c (i v) w = 0 ∧ c w (i v) = 0

variable {ι P i δ} (A : AmbientForm ι P i δ) {K : Type*} [Field K]

def AmbientForm.character (χ : Multiplicative Z →* Kˣ) (hχ : χ P.test ≠ 1) : Data B Z K where
  c := A.c
  χ := χ
  detect b hb := by
    obtain ⟨v,hv⟩ := A.hit b hb
    exact ⟨v,by rw [hv]; exact hχ⟩

include A in
theorem AmbientForm.full (χ : Multiplicative Z →* Kˣ) (hχ : χ P.test ≠ 1) :
    ∃ E : Data B Z K, (∀ g z w, E.phase (δ g z) (δ g w) = E.phase z w) ∧
      ∀ l, Summand (P.data χ hχ) E i (P.shift l) (δ (ι (κ l))) := by
  refine ⟨A.character χ hχ,?_,fun l => ⟨?_,A.agree l,?_⟩⟩
  · intro g z w
    simp only [phase,character,A.invariant]
  · intro u v
    simp only [phase,character,Parameters.data,A.on_small]
  intro z
  obtain ⟨u,w,h,hf,ho⟩ := A.decompose z
  refine ⟨u,w,h,hf l,fun v => ?_⟩
  simp [phase,character,(ho v).1,(ho v).2]

end GI.LogSquared.Classical.Twist.Data
