module

public import GITheory.Group.Height.Outer.Geck.Torus.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# A unique product expression in a list of root subgroups

The expression uses elements of the ambient group. It has no preferred
parametrization of the factors, so it transfers across a permutation
even when the fields indexing the factors depend on the root.
-/

noncomputable section

namespace GI.Geck.Bruhat

open scoped Classical

variable {G I : Type*} [Group G] {X : I → Subgroup G} {P : I → Prop} {U : Subgroup G}

structure RootOrder (X : I → Subgroup G) (P : I → Prop) (U : Subgroup G) where
  roots : List I
  nodup : roots.Nodup
  mem : ∀ i, i ∈ roots ↔ P i
  le : ∀ i, P i → X i ≤ U
  exists_factor : ∀ g ∈ U, ∃ f : I → G, (∀ i, f i ∈ X i) ∧ (roots.map f).prod = g
  unique : ∀ {f f' : I → G}, (∀ i, f i ∈ X i) → (∀ i, f' i ∈ X i) →
    (roots.map f).prod = (roots.map f').prod → ∀ i, P i → f i = f' i

namespace RootOrder

variable (C : RootOrder X P U)

def factor (u : U) : I → G := (C.exists_factor u.val u.property).choose

theorem factor_mem (u : U) (i : I) : C.factor u i ∈ X i :=
  (C.exists_factor u.val u.property).choose_spec.1 i

theorem factor_prod (u : U) : (C.roots.map (C.factor u)).prod = u.val :=
  (C.exists_factor u.val u.property).choose_spec.2

theorem factor_line (u : U) (i : I) (hi : P i) :
    u.val ∈ X i ↔ ∀ j, P j → j ≠ i → C.factor u j = 1 := by
  constructor
  · intro hu
    let x : I → G := fun j => if j = i then u.val else 1
    have hx : ∀ j, x j ∈ X j := by
      intro j
      by_cases h : j = i
      · subst j; simpa [x] using hu
      simp [x,h]
    have he : (C.roots.map x).prod = u.val := by
      rw [List.prod_map_eq_pow_single i x (fun j h _ => by simp [x,h]),
        List.count_eq_one_of_mem C.nodup ((C.mem i).mpr hi),pow_one]
      simp [x]
    intro j hj h
    rw [C.unique (C.factor_mem u) hx ((C.factor_prod u).trans he.symm) j hj]
    simp [x,h]
  intro h
  rw [← C.factor_prod u,List.prod_map_eq_pow_single i _ (fun j h' hj =>
    h j ((C.mem j).mp hj) h'),List.count_eq_one_of_mem C.nodup ((C.mem i).mpr hi),pow_one]
  exact C.factor_mem u i

theorem factors_one (u : U) (h : ∀ i, P i → C.factor u i = 1) : u = 1 := by
  apply Subtype.ext
  change u.val = 1
  rw [← C.factor_prod u]
  apply List.prod_eq_one
  intro g hg
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
  exact h i ((C.mem i).mp hi)

end RootOrder
end GI.Geck.Bruhat
end
