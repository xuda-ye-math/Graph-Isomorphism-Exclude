module

public import GITheory.Position.Batches.Supplement
public import GITheory.Group.Simple.Points
public import GIReduce.Position.Batches.Transversal

@[expose] public section

/-!
# Bounded selection of a solvable transport subgroup

The ordinary group services supply a subgroup with solvable quotient
and a supplement inside it. Their output can be compressed on the
original permutation domain. Existence of a suitable short list needs
no service hypothesis. Given that list and the computed kernel, the
right cosets are obtained by the bounded transversal algorithm.
-/

namespace GI.Position.Batches

variable {S : Type*} [Group S]

structure Selection (K : Subgroup S) (cap size : ℕ) where
  generators : List S
  solvable : Group.IsSolvable (listGroup generators)
  small : generators.length ≤ size
  index : (K ⊔ listGroup generators).index ≤ cap

attribute [instance] Selection.solvable

universe v

theorem selection_exists [Finite S] {X G : Type v} [Fintype X] [Group G]
    (f : S →* Wreath G X) {t size : ℕ} (hs : Nat.card S ≤ 2^size)
    (ht : 0 < t) (hx : Fintype.card X ≤ 2^t)
    (hl : ∀ x, Nat.card (WreathAction.localMap f x).range ≤ 2^t) :
    Nonempty (Selection ((WreathAction.slots f).kernel t) (2^(245 * Fintype.card X)) size) := by
  obtain ⟨T,hsol,hidx⟩ := factor_bound f ht hx hl
  obtain ⟨l,hl,hlen⟩ := RightAction.exists_short_generators T
  have h : listGroup (l.map T.subtype) = T := by
    rw [listGroup_map, hl, Subgroup.map_top, Subgroup.subtype_range]
  refine ⟨⟨l.map T.subtype,by rw [h]; exact hsol,?_,by rw [h]; exact hidx⟩⟩
  rw [List.length_map]
  exact (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
    (hlen.trans (T.card_le_card_group.trans hs))

namespace Selection

variable {K : Subgroup S} {cap size : ℕ} (C : Selection K cap size)

abbrev T := listGroup C.generators

variable {P : Type*} [Fintype P] [DecidableEq P] [DecidableEq S] (ρ : RightAction S P)
  (ps : List P) (hρ : Function.Injective ρ.toPerm) (hp : ∀ p, p ∈ ps)
  (s ks : List S)

def reps : List S :=
  transversals s cap ρ ps hρ hp (ks ++ C.generators)

theorem reps_spec (hs : listGroup s = ⊤) (hk : listGroup ks = K) :
    (C.reps ρ ps hρ hp s ks).length ≤ cap ∧
    Covers (K ⊔ C.T) (C.reps ρ ps hρ hp s ks) := by
  have he : listGroup (ks ++ C.generators) = K ⊔ C.T := by rw [listGroup_append, hk]
  rw [← he]
  exact transversals_spec s cap ρ ps hρ hp _ hs (by rw [he]; exact C.index)

omit [DecidableEq S] in
theorem generators_internal : listGroup (internal C.generators) = ⊤ :=
  internal_generated _

end Selection

end GI.Position.Batches
