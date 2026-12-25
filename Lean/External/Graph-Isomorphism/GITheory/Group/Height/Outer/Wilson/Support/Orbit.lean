module

public import GITheory.Group.Wilson.Action.Binary.Seed
public import GITheory.Group.Height.Outer.Wilson.Datum.Characters

@[expose] public section

/-!
# Transport of unit-parameter commutators

The torus orbit of the unit generator generates each relative root
group. On a short group the squares of the orbit supply its second
layer. Independent character values on two positive roots transport
a single binary identity to arbitrary pairs of orbit elements.
-/

namespace GI.Wilson

open scoped commutatorElement
open Binary

variable {F : Type*} [Field F] [CharP F 2] [Finite F] {τ : F ≃+* F} (hτ : Twist τ)

def orbitSet (i : Fin 16) : Set (group τ) :=
  {g | ∃ u : Fˣ, elem hτ i u.val (u.val * τ u.val) = g}

theorem orbit_closure (i : Fin 16) : Subgroup.closure (orbitSet hτ i) = X hτ i := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨u,rfl⟩
    exact elem_mem hτ i _ _
  let L := Subgroup.closure (orbitSet hτ i)
  have he (a : F) : elem hτ i a (a * τ a) ∈ L := by
    by_cases ha : a = 0
    · rw [ha,zero_mul,show elem hτ i 0 0 = 1 from Subtype.ext (rootElt_zero hτ i)]
      exact L.one_mem
    exact Subgroup.subset_closure ⟨Units.mk0 a ha,rfl⟩
  have hc (b : F) : elem hτ i 0 b ∈ L := by
    obtain ⟨a,rfl⟩ := twist_product_surjective hτ b
    have h := L.mul_mem (he a) (he a)
    rwa [elem_mul,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,zero_add] at h
  intro g hg
  obtain ⟨a,b,rfl⟩ := (mem_X_elem hτ i _).mp hg
  have hm := L.mul_mem (hc (b+a*τ a)) (he a)
  rwa [elem_mul,zero_add,zero_mul,add_zero,add_assoc,CharTwo.add_self_eq_zero,add_zero] at hm

theorem conjugate_seed (i : Fin 16) (t : H τ) (u : Fˣ) (ht : rootCharacter τ i t = u) :
    MulAut.conj t.val (seed hτ i) = elem hτ i u.val (u.val * τ u.val) := by
  change t.val * elem hτ i 1 1 * t.val⁻¹ = _
  rw [rootCharacter_scale,ht,mul_one,mul_one]

theorem orbit_commutator (i j : Fin 16) (hj : j.val < 8) (h : i < j)
    (K : Subgroup (group τ)) (hk : ∀ k : Fin 16, i < k → k < j → X hτ k ≤ K)
    (a : group τ) (ha : a ∈ orbitSet hτ i) (b : group τ) (hb : b ∈ orbitSet hτ j) :
    ⁅a,b⁆ ∈ K := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  obtain ⟨t,ht,hs⟩ := rootCharacter_pair hτ i j (by omega) h.ne u v
  rw [← conjugate_seed hτ i t u ht,← conjugate_seed hτ j t v hs,← map_commutatorElement]
  apply positive_commutator hτ i j hj h (K.comap (MulAut.conj t.val).toMonoidHom)
  intro k hi hj x hx
  exact hk k hi hj ((Subgroup.mem_normalizer_iff.mp (H_normalizes_X hτ k t.property) x).mp hx)

end GI.Wilson
