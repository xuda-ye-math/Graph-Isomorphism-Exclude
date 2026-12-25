module

public import GITheory.LogSquared.Classical.Volume
public import GITheory.LogSquared.Classical.Lines

@[expose] public section

/-!
# A polynomial family of rational lines in the linear series

The map into the acting group is the natural projective quotient
followed by conjugation. The hypotheses concern a genuine lift on
the space where the lines are wanted. No bounds on indices or
subgroup chains are inputs.
-/

namespace GI.LogSquared.Classical.Natural
open Matrix Module GI.FiniteAlgebra
open scoped MatrixGroups

variable {F K V : Type*} [Field F] [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} {J : Subgroup (MulAut PSL(n+2,F))}

def innerMap (hJ : Simple.inner PSL(n+2,F) ≤ J) : SL(n+2,F) →* J :=
  (MulAut.conj.comp (LinearRoot.proj (Fin (n+2)) F)).codRestrict J
    (fun g => hJ ⟨LinearRoot.proj _ _ g,rfl⟩)

theorem inner_range (hJ : Simple.inner PSL(n+2,F) ≤ J) :
    (innerMap hJ).range.map J.subtype = Simple.inner PSL(n+2,F) := by
  ext a
  constructor
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨LinearRoot.proj _ _ g,rfl⟩
  rintro ⟨t,rfl⟩
  obtain ⟨g,rfl⟩ := LinearRoot.proj_surj t
  exact ⟨innerMap hJ g,⟨g,rfl⟩,rfl⟩

variable [Fintype F] [FiniteDimensional K V]

theorem inner_index (hJ : Simple.inner PSL(n+2,F) ≤ J) :
    (innerMap hJ).range.index ≤ Nat.card (Simple.Outer PSL(n+2,F)) := by
  have h := Subgroup.index_map_subtype (innerMap hJ).range
  rw [inner_range,Subgroup.index_eq_card] at h
  exact (Nat.le_mul_of_pos_right _ J.index_pos).trans h.symm.le

omit [FiniteDimensional K V] in
theorem not_trivial {G : Type*} [Group G] {ρ : G →* (V ≃ₗ[K] V)}
    (hi : GI.Linear.Irreducible ρ) (hh : 2 ≤ finrank K V) : ρ ≠ 1 := by
  have := hi.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  rintro rfl
  have he := hi.invariant (K ∙ x) (fun _ _ h => h)
  rcases he with h|h
  · exact hx (Submodule.span_singleton_eq_bot.mp h)
  have h1 := finrank_span_singleton (K := K) hx
  rw [h,finrank_top] at h1
  omega

theorem linear_family {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (hn : 1 ≤ n) (hp : (p : K) ≠ 0) (hh : 2 ≤ finrank K V)
    (hJ : Simple.inner PSL(n+2,F) ≤ J) (Q : ProjectiveRight K J V)
    (ρ : SL(n+2,F) →* (V ≃ₗ[K] V)) (hi : GI.Linear.Irreducible ρ)
    (hl : Lifts Q (innerMap hJ) ρ) : Nonempty (Family Q ((finrank K V)^42)) := by
  have := hi.nontrivial
  obtain ⟨x,hx,h⟩ := short_orbit (by rw [Fintype.card_fin]; omega) hp ρ
  apply family Q (innerMap hJ) ρ hl hi hx h
  have he := (inner_index hJ).trans (outer_price hn hp ρ (not_trivial hi hh))
  rw [show 42 = 24+18 by rfl,pow_add]
  exact Nat.mul_le_mul_right _ he

end GI.LogSquared.Classical.Natural
