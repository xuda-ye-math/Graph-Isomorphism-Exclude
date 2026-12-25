module

public import GITheory.Group.Linear.Family.Balance

@[expose] public section

/-!
# Two commuting factors of an irreducible family

The algebra spanned by one factor acts isotypically. Indeed, each
isotypic component is stable under the other factors. Consequently
either the first image or its entire linear centralizer has order at
most the size of the representation space.
-/

namespace GI.Linear.Family

open Module

variable {ι A B : Type*} [Group A] [Group B] {G : ι → Type*} [∀ i, Group (G i)]
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def algebra (σ : A →* (V ≃ₗ[K] V)) : Subalgebra K (End K V) :=
  Algebra.adjoin K (Set.range (fun a => (σ a).toLinearMap))

def op (σ : A →* (V ≃ₗ[K] V)) (a : A) : algebra σ :=
  ⟨(σ a).toLinearMap, Algebra.subset_adjoin (Set.mem_range_self a)⟩

def linear (σ : A →* (V ≃ₗ[K] V)) (g : V ≃ₗ[K] V)
    (h : ∀ a x, g (σ a x) = σ a (g x)) : End (algebra σ) V where
  toFun := g
  map_add' := g.map_add
  map_smul' r x := by
    have hle : algebra σ ≤ Subalgebra.centralizer K {g.toLinearMap} := by
      apply Algebra.adjoin_le
      rintro _ ⟨a,rfl⟩
      apply (Subalgebra.mem_centralizer_iff K).mpr
      rintro _ rfl
      exact LinearMap.ext (h a)
    have he := (Subalgebra.mem_centralizer_iff K).mp (hle r.property)
      g.toLinearMap (Set.mem_singleton _)
    exact DFunLike.congr_fun he x

theorem card_le_algebra [Finite V] (σ : A →* (V ≃ₗ[K] V)) :
    Nat.card σ.range ≤ Nat.card (algebra σ) := by
  have : Finite (End K V) := Finite.of_injective
    (fun f : End K V => (f : V → V)) (fun _ _ h => LinearMap.ext (congrFun h))
  let f (g : σ.range) : algebra σ := ⟨g.val.toLinearMap,by
    obtain ⟨g,⟨a,rfl⟩⟩ := g
    exact (op σ a).property⟩
  exact Nat.card_le_card_of_injective f fun _ _ he =>
    Subtype.ext (LinearEquiv.toLinearMap_injective (congrArg Subtype.val he))

theorem card_le_end [Finite V] (σ : A →* (V ≃ₗ[K] V)) (τ : B →* (V ≃ₗ[K] V))
    (hc : ∀ b a x, τ b (σ a x) = σ a (τ b x)) :
    Nat.card τ.range ≤ Nat.card (End (algebra σ) V) := by
  have : Finite (End (algebra σ) V) := Finite.of_injective
    (fun f : End (algebra σ) V => (f : V → V)) (fun _ _ h => LinearMap.ext (congrFun h))
  let f (g : τ.range) : End (algebra σ) V := linear σ g.val (by
    obtain ⟨g,⟨b,rfl⟩⟩ := g
    exact hc b)
  exact Nat.card_le_card_of_injective f fun _ _ he =>
    Subtype.ext (LinearEquiv.ext (fun x => DFunLike.congr_fun he x))

variable {s : Finset ι} {f : ∀ i, G i →* (V ≃ₗ[K] V)}

theorem Simple.homogeneous (hs : Simple s f) (hc : Commuting s f)
    {i : ι} (hi : i ∈ s) (S : Submodule (algebra (f i)) V) [IsSimpleModule (algebra (f i)) S] :
    isotypicComponent (algebra (f i)) V S = ⊤ := by
  let U := isotypicComponent (algebra (f i)) V S
  have hU : Invariant s f (U.restrictScalars K) := by
    intro j hj g x hx
    by_cases hji : j = i
    · subst j
      exact U.smul_mem (op (f i) g) hx
    let e := linear (f i) (f j g) (hc j hj i hi hji g)
    exact LinearMap.le_comap_isotypicComponent S e hx
  have hinj := Submodule.restrictScalars_injective K (algebra (f i)) V
  rcases hs _ hU with hb|ht
  · rw [← Submodule.restrictScalars_bot K (algebra (f i)) V] at hb
    exact ((bot_lt_isotypicComponent S).ne' (hinj hb)).elim
  rw [← Submodule.restrictScalars_top K (algebra (f i)) V] at ht
  exact hinj ht

theorem Simple.small [Finite V] [Nontrivial V] (hs : Simple s f) (hc : Commuting s f)
    {i : ι} (hi : i ∈ s) :
    Nat.card (f i).range ≤ Nat.card V ∨ Nat.card (End (algebra (f i)) V) ≤ Nat.card V := by
  obtain ⟨S,hS⟩ := IsAtomic.exists_atom (Submodule (algebra (f i)) V)
  have := isSimpleModule_iff_isAtom.mpr hS
  exact (Balance.of_component S (hs.homogeneous hc hi S)).imp_left
    ((card_le_algebra (f i)).trans ·)

theorem Simple.pair [Finite V] [Nontrivial V] (hs : Simple s f) (hc : Commuting s f)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    Nat.card (f i).range ≤ Nat.card V ∨ Nat.card (f j).range ≤ Nat.card V :=
  (hs.small hc hi).imp_right
    ((card_le_end (f i) (f j) (hc j hj i hi hne.symm)).trans ·)

end GI.Linear.Family
