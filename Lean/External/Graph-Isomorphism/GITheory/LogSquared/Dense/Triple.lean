module

public import GITheory.Group.LinearRoot.Elements

@[expose] public section

/-!
# Large direction spaces with a common nonzero vector

In a family of subspaces of dimension above two thirds of the ambient
dimension, every three have a nonzero vector in common. If a functional
does not vanish there, each subspace is spanned by its section in the
kernel and the very same line.
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
open Module
variable {F V I : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {s : ℕ}

theorem triple (A B C : Submodule F V)
    (ha : finrank F A = s) (hb : finrank F B = s) (hc : finrank F C = s)
    (hs : 2 * finrank F V < 3*s) : ∃ x : V, x ∈ A ∧ x ∈ B ∧ x ∈ C ∧ x ≠ 0 := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq A B
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ B) C
  have h₃ := (A ⊔ B).finrank_le
  have h₄ := (A ⊓ B ⊔ C).finrank_le
  have h : A ⊓ B ⊓ C ≠ ⊥ := by
    intro he
    have := Submodule.finrank_eq_zero.mpr he
    omega
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨x,hx.1.1,hx.1.2,hx.2,hne⟩

omit [FiniteDimensional F V] in
theorem slice (A B : Submodule F V) (f : V →ₗ[F] F) (x : V)
    (hx : x ∈ A) (hn : f x ≠ 0)
    (h : ∀ y ∈ A, f y = 0 → y ∈ B) : A ≤ B ⊔ F ∙ x := by
  intro y hy
  let c := f y / f x
  refine Submodule.mem_sup.mpr ⟨y - c • x, h _ (A.sub_mem hy (A.smul_mem _ hx)) ?_,
    c • x, Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)),
    sub_add_cancel _ _⟩
  rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]

theorem line_bound (B : Submodule F V) (x : V) (hx : x ≠ 0) :
    finrank F (B ⊔ F ∙ x : Submodule F V) ≤ finrank F B + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq B (F ∙ x)
  rw [finrank_span_singleton hx] at h
  omega

end GI.LogSquared.Dense
