module

public import GITheory.Group.Simple.Power
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Short point tests and changes of domain

A short point test is a nonempty set whose pointwise stabilizer
misses a specified element of the quotient. A point in a smaller
domain can be lifted to a single point when fixing the lift forces
fixing that point. A test inside a block can be used globally because
it is nonempty.
-/

namespace GI.RightAction

variable {G H T X Y : Type*} [Group G] [Group H] [Group T]

def ShortTest (ρ : RightAction G X) (p : G →* T) : Prop :=
  ∃ s : Finset X, s.Nonempty ∧ s.card ≤ 1 + Nat.log 2 (Nat.card X) ∧
    ∃ t, ∀ g, (∀ x ∈ s, ρ.act x g = x) → p g ≠ t

namespace ShortTest

variable {ρ : RightAction G X} {σ : RightAction H Y} {p : G →* T} {q : H →* T}

theorem of_list (s : List X) (hs : s ≠ []) (hl : s.length ≤ 1 + Nat.log 2 (Nat.card X))
    (t : T) (h : ∀ g, (∀ x ∈ s, ρ.act x g = x) → p g ≠ t) : ρ.ShortTest p := by
  classical
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hs
  exact ⟨s.toFinset, ⟨x, List.mem_toFinset.mpr hx⟩, s.toFinset_card_le.trans hl,
    t, fun g hg => h g (fun y hy => hg y (List.mem_toFinset.mpr hy))⟩

theorem singleton (x : X) (t : T) (h : ∀ g ∈ ρ.stabilizer x, p g ≠ t) :
    ρ.ShortTest p :=
  ⟨{x}, Finset.singleton_nonempty _, by simp, t, fun g hg => h g (hg x (Finset.mem_singleton_self _))⟩

theorem pair [Finite X] [Nontrivial X] (x y : X) (t : T)
    (h : ∀ g ∈ ρ.stabilizer x, ρ.act y g = y → p g ≠ t) : ρ.ShortTest p := by
  have hlog := Nat.log_pos (by decide : 1 < 2) (Finite.one_lt_card (α := X))
  exact of_list [x, y] (by simp) (by simp; omega) t
    (fun g hg => h g (hg x (by simp)) (hg y (by simp)))

theorem lift (f : G →* H) (u : Y → X) (hn : Nat.card Y ≤ Nat.card X)
    (hp : ∀ g, q (f g) = p g)
    (hu : ∀ g y, ρ.act (u y) g = u y → σ.act y (f g) = y)
    (h : σ.ShortTest q) : ρ.ShortTest p := by
  classical
  obtain ⟨s, hs, hl, t, ht⟩ := h
  refine ⟨s.image u, hs.image u, Finset.card_image_le.trans
    (hl.trans (Nat.add_le_add_left (Nat.log_mono_right hn) _)), t, ?_⟩
  intro g hg
  rw [← hp]
  exact ht (f g) (fun y hy => hu g y (hg _ (Finset.mem_image_of_mem u hy)))

theorem block (K : Subgroup G) (τ : RightAction K Y) (u : Y → X)
    (hn : Nat.card Y ≤ Nat.card X)
    (hk : ∀ g y, ρ.act (u y) g = u y → g ∈ K)
    (hu : ∀ (g : K) y, ρ.act (u y) g.val = u y → τ.act y g = y)
    (h : τ.ShortTest (p.comp K.subtype)) : ρ.ShortTest p := by
  classical
  obtain ⟨s, hs, hl, t, ht⟩ := h
  refine ⟨s.image u, hs.image u, Finset.card_image_le.trans
    (hl.trans (Nat.add_le_add_left (Nat.log_mono_right hn) _)), t, ?_⟩
  intro g hg
  obtain ⟨y, hy⟩ := hs
  have hmem := hk g y (hg _ (Finset.mem_image_of_mem u hy))
  exact ht ⟨g, hmem⟩ (fun z hz => hu _ z (hg _ (Finset.mem_image_of_mem u hz)))

/-- Only the faithful image is needed at a primitive leaf. -/
theorem of_range (ρ : RightAction G X) (p : G →* T) (hp : Function.Surjective p)
    (hker : ρ.toPerm.ker ≤ p.ker)
    (h : ∀ q : ρ.toPerm.range →* T, Function.Surjective q →
      (ofPerm ρ.toPerm.range.subtype).ShortTest q) : ρ.ShortTest p := by
  obtain ⟨q, hq, he⟩ := Simple.descend_range ρ.toPerm p hp hker
  refine lift ρ.toPerm.rangeRestrict id le_rfl he ?_ (h q hq)
  intro g y hy
  change (ρ.toPerm g)⁻¹ y = y
  rwa [ρ.inv_toPerm_apply]

end ShortTest

/-- Complete generator lists whose length is bounded by binary log
of the group order. This assertion only concerns existence. -/
theorem exists_short_generators (G : Type*) [Group G] [Finite G] :
    ∃ s : List G, listGroup s = ⊤ ∧ 2 ^ s.length ≤ Nat.card G := by
  let _ := Fintype.ofFinite G
  let l := (Finset.univ : Finset G).toList
  have hgen : listGroup l = ⊤ := top_unique fun g _ =>
    Subgroup.subset_closure (show g ∈ l from Finset.mem_toList.mpr (Finset.mem_univ g))
  exact ⟨compressGenerators l, (listGroup_compressGenerators _).trans hgen,
    (compressWith_order groupMember_spec l).trans (Subgroup.card_le_card_group _)⟩

end GI.RightAction
