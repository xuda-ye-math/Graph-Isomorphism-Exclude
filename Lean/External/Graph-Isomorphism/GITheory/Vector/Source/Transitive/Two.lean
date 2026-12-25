module

public import GITheory.Vector.Source.Transitive.Main

@[expose] public section

/-!
# A subdirect product of two transitive sources

Assign each factor to a projection whose kernel that factor kills.
If the first kernel survives, it maps onto the simple factor, so the
commutator test forces the second kernel to die. The original joint
surjectivity gives joint surjectivity for each assigned subfamily.
-/

namespace GI.Vector.Source

open Simple Function

variable {G : Type*} [Group G] {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, Group (T i)] [∀ i, Finite (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)] {c : ℕ}

theorem two_images (hc : 1 ≤ c) (outer : OuterSections c)
    (π₁ : G →* Equiv.Perm X) (π₂ : G →* Equiv.Perm Y)
    (ht₁ : ∀ x y, ∃ g, π₁ g x = y) (ht₂ : ∀ x y, ∃ g, π₂ g x = y)
    (f : G →* ∀ i, T i) (hf : Surjective f) (hk : π₁.ker ⊓ π₂.ker ≤ f.ker) :
    ∏ i, minIndex (T i) ≤ Nat.card X ^ (2*c) * Nat.card Y ^ (2*c) := by
  classical
  let P := fun i => π₁.ker ≤ (coord f i).ker
  let Q := fun i => ¬ P i
  have h₂ (i : Subtype Q) : π₂.ker ≤ (coord f i.val).ker := by
    apply kill_of_inf _ _ π₁.ker (map_ker_eq_top _ (coord_surjective hf i.val) π₁ i.property)
    rw [inf_comm]
    exact fun _ hx => congrFun (MonoidHom.mem_ker.mp (hk hx)) _
  rw [← Fintype.prod_subtype_mul_prod_subtype P]
  exact Nat.mul_le_mul
    (transitive_image hc outer π₁ ht₁ _ (project_surjective hf P) (le_ker fun i => i.property))
    (transitive_image hc outer π₂ ht₂ _ (project_surjective hf Q) (le_ker h₂))

theorem two_transitive_of_order (hc : 1 ≤ c) (outer : OuterOrder.{0} c)
    (π₁ : G →* Equiv.Perm X) (π₂ : G →* Equiv.Perm Y)
    (ht₁ : ∀ x y, ∃ g, π₁ g x = y) (ht₂ : ∀ x y, ∃ g, π₂ g x = y)
    (f : G →* ∀ i, T i) (hf : Surjective f) (hk : π₁.ker ⊓ π₂.ker ≤ f.ker) :
    ∏ i, minIndex (T i) ≤ Nat.card X ^ (2*c) * Nat.card Y ^ (2*c) :=
  two_images hc (.of_order outer) π₁ π₂ ht₁ ht₂ f hf hk

theorem two_transitive (outer : OuterSolvable.{0})
    (π₁ : G →* Equiv.Perm X) (π₂ : G →* Equiv.Perm Y)
    (ht₁ : ∀ x y, ∃ g, π₁ g x = y) (ht₂ : ∀ x y, ∃ g, π₂ g x = y)
    (f : G →* ∀ i, T i) (hf : Surjective f) (hk : π₁.ker ⊓ π₂.ker ≤ f.ker) :
    ∏ i, minIndex (T i) ≤ Nat.card X ^ 2 * Nat.card Y ^ 2 :=
  two_images (le_refl 1) (.of_solvable outer) π₁ π₂ ht₁ ht₂ f hf hk

end GI.Vector.Source
