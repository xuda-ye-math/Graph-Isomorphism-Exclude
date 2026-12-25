module

public import GITheory.Group.Linear.Family.Pair
public import GITheory.Group.Linear.Family.Half

@[expose] public section

/-!
# One exceptional component in an irreducible commuting family

Attach a positive integer to each perfect factor that is at most the
order of every nontrivial image of that factor. After one largest
integer is omitted, the product is at most the square of the size of
the representation space. The omitted factor is the only one that
can have an image larger than the space itself.
-/

namespace GI.Linear.Family

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {s : Finset ι} {f : ∀ i, G i →* (V ≃ₗ[K] V)}

theorem constituent [Finite V] {W : Submodule K V} (hw : Invariant s f W)
    (hb : W ≠ ⊥) :
    ∃ (U : Submodule K V) (hu : Invariant s f U),
      U ≤ W ∧ U ≠ ⊥ ∧ Simple s hu.restrict := by
  let X := {U : Submodule K V | Invariant s f U ∧ U ≤ W ∧ U ≠ ⊥}
  obtain ⟨U,hU⟩ := (Set.toFinite X).exists_minimal ⟨W,hw,le_rfl,hb⟩
  have hu := hU.1.1
  refine ⟨U,hu,hU.1.2.1,hU.1.2.2,?_⟩
  intro R hR
  by_cases h : R = ⊥
  · exact Or.inl h
  have hi := Submodule.map_injective_of_injective U.subtype_injective
  have he : R.map U.subtype ∈ X := by
    refine ⟨?_,(U.map_subtype_le R).trans hU.1.2.1,fun he =>
      h (hi (he.trans (Submodule.map_bot _).symm))⟩
    rintro i h' g _ ⟨v,hv,rfl⟩
    exact ⟨_,hR i h' g v hv,hu.restrict_apply h' g v⟩
  exact Or.inr (hi ((le_antisymm (U.map_subtype_le R) (hU.2 he (U.map_subtype_le R))).trans
    U.map_subtype_top.symm))

def Floor (A : Type*) [Group A] (b : ℕ) : Prop :=
  ∀ N : Subgroup A, ∀ [N.Normal], N ≠ ⊤ → b ≤ Nat.card (A ⧸ N)

theorem Floor.range {A B : Type*} [Group A] [Group B] {b : ℕ} (h : Floor A b)
    (f : A →* B) (hf : f ≠ 1) : b ≤ Nat.card f.range :=
  (h f.ker (mt MonoidHom.ker_eq_top_iff.mp hf)).trans
    (Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv).le

variable [Finite K] [Finite V] [DecidableEq ι] [∀ i, Group.IsPerfect (G i)]

theorem Simple.shrink (hs : Simple s f) (ha : Active s f) (hc : Commuting s f)
    {i : ι} (hi : i ∈ s) :
    ∃ (U : Submodule K V) (hu : Invariant (s.erase i) f U),
      Active (s.erase i) hu.restrict ∧ Simple (s.erase i) hu.restrict ∧
      Nat.card U ^ 2 ≤ Nat.card V := by
  obtain ⟨W,hw,_,hpos,hhalf⟩ := hs.half ha hc hi
  obtain ⟨U,hu,hle,hb,hs'⟩ := constituent hw (fun h =>
    hpos.ne' (Submodule.finrank_eq_zero.mpr h))
  refine ⟨U,hu,hs.restrict_active ha hc (Finset.erase_subset _ _) hu hb,hs',?_⟩
  rw [Module.natCard_eq_pow_finrank (K := K) (V := U),
    Module.natCard_eq_pow_finrank (K := K) (V := V),← pow_mul,mul_comm]
  exact Nat.pow_le_pow_right Nat.card_pos
    ((Nat.mul_le_mul_left 2 (Submodule.finrank_mono hle)).trans hhalf)

theorem Simple.except {V : Type*} [AddCommGroup V] [Module K V] [Finite V]
    {s : Finset ι} {f : ∀ i, G i →* (V ≃ₗ[K] V)} (hs : Simple s f) (ha : Active s f) (hc : Commuting s f)
    (b : ι → ℕ) (hb : ∀ i, Floor (G i) (b i))
    {i : ι} (hi : i ∈ s) (hm : ∀ j ∈ s, b j ≤ b i) :
    ∏ j ∈ s.erase i, b j ≤ Nat.card V ^ 2 := by
  rcases (s.erase i).eq_empty_or_nonempty with he|hne
  · rw [he, Finset.prod_empty]
    exact Nat.one_le_pow _ _ Nat.card_pos
  obtain ⟨j,hj,hmax⟩ := (s.erase i).exists_max_image b hne
  obtain ⟨hne',hjs⟩ := Finset.mem_erase.mp hj
  have := ha.nontrivial hi
  have hcost : b j ≤ Nat.card V := by
    rcases hs.pair hc hjs hi hne' with h|h
    · exact ((hb j).range _ (ha _ hjs)).trans h
    · exact (hm j hjs).trans (((hb i).range _ (ha _ hi)).trans h)
  obtain ⟨U,hu,ha',hs',hu'⟩ := hs.shrink ha hc hi
  have hc' := hu.restrict_commuting (hc.mono (Finset.erase_subset i s))
  have hrest := hs'.except ha' hc' b hb hj hmax
  rw [← Finset.mul_prod_erase _ b hj,pow_two]
  exact Nat.mul_le_mul hcost (hrest.trans hu')
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem hi

end GI.Linear.Family
