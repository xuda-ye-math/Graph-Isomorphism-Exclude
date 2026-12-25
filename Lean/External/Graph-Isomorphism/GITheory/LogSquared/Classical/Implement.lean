module

public import GITheory.LogSquared.Classical.Copies
public import GITheory.LogSquared.Classical.Split

@[expose] public section

/-!
# Projective implementation of symmetries of the multiplier

The group permutes the indices on the left. We implement the inverse
permutation to match the project's convention for projective right
actions. A central section returns the desired genuine left action.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module GI.FiniteAlgebra

variable {U Z K V : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K]
    [AddCommGroup V] [Module K V] (D : Data U Z K) (A : U → (V ≃ₗ[K] V))
    [IsAlgClosed K] [Nontrivial V] [FiniteDimensional K V]

def Implements (e : U ≃+ U) (T : V ≃ₗ[K] V) : Prop :=
  ∀ z x, T (A z x) = A (e z) (T x)

theorem unique (ha : D.Acts A) (hs : Simple A) (e : U ≃+ U) (S T : V ≃ₗ[K] V)
    (hS : Implements A e S) (hT : Implements A e T) :
    ∃ a : Kˣ, ∀ x, S x = (a : K) • T x := by
  let R := S.trans T.symm
  have he (w : U) : (A w).conj R.toLinearMap = D.weight 0 w • R.toLinearMap := by
    have hw : D.weight 0 w = 1 := by simp [weight]
    rw [hw,one_smul]
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (A w).surjective x
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
    change A w (T.symm (S y)) = T.symm (S (A w y))
    apply T.injective
    rw [hT,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hS]
  obtain ⟨a,h⟩ := D.weight_line A ha hs _ 0 he
  have hr (x : V) : S x = a • T x := by
    have h0 : A 0 x = x := by
      apply (A 0).injective
      rw [ha]
      simp [phase]
    have hx : T.symm (S x) = a • A 0 x := DFunLike.congr_fun h x
    rw [h0] at hx
    rw [← T.apply_symm_apply (S x),hx,map_smul]
  have hn : a ≠ 0 := by
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    intro h0
    apply hx
    apply S.injective
    rw [hr,h0,zero_smul,map_zero]
  exact ⟨Units.mk0 a hn,hr⟩

variable [Fintype U]

omit [IsAlgClosed K] [FiniteDimensional K V] in
theorem symmetry (ha : D.Acts A) (hs : Simple A) (hc : (Fintype.card U : K) ≠ 0)
    (e : U ≃+ U) (he : ∀ z w, D.phase (e z) (e w) = D.phase z w) :
    ∃ T, Implements A e T := by
  let B := fun z => A (e z)
  have hb : D.Acts B := by
    intro z w x
    unfold B
    rw [ha,he,map_add]
  have ht : Simple B := by
    intro S hn h
    apply hs S hn
    intro w
    obtain ⟨z,rfl⟩ := e.surjective w
    exact h z
  exact D.equivalent A B ha hb hc hs ht

variable {G : Type*} [Group G] (π : G → (U ≃+ U))

theorem projective (ha : D.Acts A) (hs : Simple A) (hc : (Fintype.card U : K) ≠ 0)
    (hmul : ∀ g h z, π (g*h) z = π g (π h z))
    (hp : ∀ g z w, D.phase (π g z) (π g w) = D.phase z w) :
    ∃ Q : ProjectiveRight K G V, ∀ g, Implements A (π g) (Q.act g⁻¹) := by
  choose T hT using fun g => D.symmetry A ha hs hc (π g) (hp g)
  have hm (g h : G) : Implements A (π (g*h)⁻¹) ((T g⁻¹).trans (T h⁻¹)) := by
    intro z x
    rw [LinearEquiv.trans_apply,hT,hT,mul_inv_rev,hmul]
    rfl
  refine ⟨⟨fun g => T g⁻¹,fun g h =>
    D.unique A ha hs _ _ _ (hT (g*h)⁻¹) (hm g h)⟩,?_⟩
  intro g
  change Implements A (π g) (T g⁻¹⁻¹)
  rw [inv_inv]
  exact hT g

theorem genuine (ha : D.Acts A) (hs : Simple A) (hc : (Fintype.card U : K) ≠ 0)
    (hmul : ∀ g h z, π (g*h) z = π g (π h z))
    (hp : ∀ g z w, D.phase (π g z) (π g w) = D.phase z w)
    (split : ∀ Q : ProjectiveRight K G V, Natural.Splits Q (MonoidHom.id G)) :
    ∃ ρ : G →* (V ≃ₗ[K] V), ∀ g, Implements A (π g) (ρ g) := by
  obtain ⟨Q,hQ⟩ := D.projective A π ha hs hc hmul hp
  obtain ⟨σ,hσ⟩ := split Q
  let ρ : G →* (V ≃ₗ[K] V) :=
    (MonoidHom.snd _ _).comp ((Natural.pullback Q (MonoidHom.id G)).subtype.comp σ)
  refine ⟨ρ,?_⟩
  intro g z x
  have hg : (σ g).val.1 = g := hσ g
  have hal : Natural.Align Q (MonoidHom.id G) (σ g).val.1 (ρ g) := (σ g).property
  rw [hg] at hal
  obtain ⟨a,he⟩ := hal
  have he' (y : V) : Q.act g⁻¹ y = (a : K) • ρ g y := he y
  apply smul_right_injective V a.ne_zero
  dsimp only
  rw [← he',hQ g,he',map_smul]

end GI.LogSquared.Classical.Twist.Data
