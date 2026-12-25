module

public import GITheory.Group.Simple.Alternating.Natural
public import GITheory.Group.Simple.ShortPoints

@[expose] public section

/-!
# Outer automorphisms of the natural alternating groups

For degree at least seven the quotient of the automorphism group by
inner automorphisms has order two. The outer-solvability input used
in the short point theorem can therefore exclude every such simple
group, independently of its chosen presentation.
-/

namespace GI.Simple

universe u

variable {G H : Type*} [Group G] [Group H]

theorem inner_congr (e : G ≃* H) :
    (inner G).map (MulAut.congr e).toMonoidHom = inner H := by
  have he (x : G) : MulAut.congr e (MulAut.conj x) = MulAut.conj (e x) := by
    apply MulEquiv.ext
    intro y
    simp [MulAut.congr_apply, MulAut.conj_apply]
  apply Subgroup.ext
  intro f
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, (he x).symm⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := e.surjective x
    exact ⟨_, ⟨y, rfl⟩, he y⟩

noncomputable def outerCongr (e : G ≃* H) : Outer G ≃* Outer H :=
  QuotientGroup.congr (inner G) (inner H) (MulAut.congr e) (inner_congr e)

theorem alternating_outer_card {X : Type*} [Fintype X] [DecidableEq X] (hx : 7 ≤ Nat.card X) :
    Nat.card (Outer (alternatingGroup X)) = 2 := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have h : (alternatingGroup X).map (MulAut.conjNormal (H := alternatingGroup X)) =
      inner (alternatingGroup X) := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, MulAut.conjNormal_val.symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g.val, g.property, MulAut.conjNormal_val⟩
  rw [show Nat.card (Outer (alternatingGroup X)) = (inner (alternatingGroup X)).index from rfl,
    ← h, Subgroup.index_map_of_bijective (Alternating.conjugation_bijective hx),
    alternatingGroup.index_eq_two]

theorem alternating_outer_abelian {X : Type*} [Fintype X] [DecidableEq X] (hx : 7 ≤ Nat.card X)
    (e : G ≃* alternatingGroup X) : IsMulCommutative (Outer G) := by
  have h : Nat.card (Outer G) = 2 :=
    (Nat.card_congr (outerCongr e).toEquiv).trans (alternating_outer_card hx)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (Outer G) := isCyclic_of_prime_card h
  exact IsCyclic.isMulCommutative

theorem alternating_outer_derived {X : Type*} [Fintype X] [DecidableEq X] (hx : 7 ≤ Nat.card X)
    (e : G ≃* alternatingGroup X) : Subgroup.derivedSeries (Outer G) 1 = ⊥ :=
  (commutator_eq_bot_iff (Outer G)).mpr (alternating_outer_abelian hx e)

def NaturalAlternating (T : Type*) [Group T] : Prop :=
  ∃ n : ℕ, 7 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n))

theorem outerSolvable_of_remaining
    (h : ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
      ¬ NaturalAlternating T → Group.IsSolvable (Outer T)) : OuterSolvable.{u} := by
  intro T _ _ _ _
  by_cases ha : NaturalAlternating T
  · obtain ⟨n, hn, ⟨e⟩⟩ := ha
    have := alternating_outer_abelian (show 7 ≤ Nat.card (Fin n) by simpa using hn) e
    infer_instance
  · exact h T ha

end GI.Simple
