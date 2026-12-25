module

public import GITheory.Abelian.Heavy.Alternative
public import GITheory.Abelian.Preliminary.Label

@[expose] public section

/-!
# Uniform choice of the preliminary branch

The local groups remain isomorphic even when the common top is no
longer transitive. Any successful coordinate therefore supplies a
successful subgroup at every coordinate. The numerical alternative
retains the local price as a parameter.
-/

namespace GI.Abelian.Preliminary

open GI.Height Subgroup

theorem transfer {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
    {E : Subgroup A} [E.Normal] (h : Heavy.Accept E) (e : A ≃* B) :
    ∃ F : Subgroup B, ∃ _ : F.Characteristic, Heavy.Accept F := by
  let F := E.map e.toMonoidHom
  have : F.Normal := (inferInstance : E.Normal).map e.toMonoidHom e.surjective
  let f : E ≃* F := E.equivMapOfInjective e.toMonoidHom e.injective
  have ok : Heavy.Accept F := by
    refine ⟨?_,?_,?_⟩
    · have := h.perfect
      exact Group.IsPerfect.ofSurjective (f := f.toMonoidHom) f.surjective
    · intro N hN
      rcases h.separation (N.comap e.toMonoidHom) (hN.comap _) with a | b
      · exact Or.inl (map_le_iff_le_comap.mpr a)
      right
      intro y hy
      obtain ⟨x,rfl⟩ := e.surjective y
      exact map_centralizer_le_centralizer_image (E : Set A) e.toMonoidHom
        (mem_map_of_mem _ (b (show x ∈ N.comap e.toMonoidHom from hy)))
    · have a := mass.congr (QuotientGroup.congr E F e rfl)
      have b := mass.congr (centerCongr f)
      have c := mass.congr (QuotientGroup.congr _ _ f (map_center_eq f))
      rw [← a,← b,← c]
      exact h.strict
  exact ⟨F,ok.characteristic,ok⟩

variable {I : Type*} {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]

def success (A : Type) [Group A] [Finite A] :=
  ∃ E : Subgroup A, ∃ _ : E.Normal, Heavy.Accept E

theorem uniform (equiv : ∀ i j, Nonempty (K i ≃* K j)) :
    (∀ i, ¬ success (K i)) ∨
      ∃ E : ∀ i, Subgroup (K i), ∃ _ : ∀ i, (E i).Characteristic,
      ∀ i, Heavy.Accept (E i) := by
  by_cases h : ∃ i, success (K i)
  · obtain ⟨i,E,_,he⟩ := h
    have aux (j : I) : ∃ F : Subgroup (K j), ∃ _ : F.Characteristic, Heavy.Accept F := by
      obtain ⟨e⟩ := equiv i j
      exact transfer he e
    choose F hF hf using aux
    exact Or.inr ⟨F,hF,hf⟩
  exact Or.inl (not_exists.mp h)

structure Prices (K : I → Type) [∀ i, Group (K i)] [∀ i, Finite (K i)]
    (v : I → ℕ) (c : ℕ) where
  size : I → ℕ
  budget : I → ℕ
  estimates : ∀ i, Heavy.Bounds (K i) (size i) (budget i)
  positive : ∀ i, 0 < size i
  price : ∀ i, Nat.log 2 (size i) + budget i ≤ c * v i

namespace Prices

variable {v : I → ℕ} {c : ℕ} (p : Prices K v c)
include p

theorem small (h : ∀ i, ¬ success (K i)) (i : I) :
    mass (K i) ≤ 3*c*v i := by
  rw [mul_assoc]
  exact ((p.estimates i).rejected (p.positive i)
    (fun E hE a => h i ⟨E,hE,a⟩)).trans (Nat.mul_le_mul_left 3 (p.price i))

theorem large {E : ∀ i, Subgroup (K i)} [∀ i, (E i).Normal] (h : ∀ i, Heavy.Accept (E i))
    (i : I) : mass (K i ⧸ E i) + mass (center (E i)) ≤ c * v i :=
  ((p.estimates i).accepted (p.positive i) (h i)).trans (p.price i)

end Prices

end GI.Abelian.Preliminary
