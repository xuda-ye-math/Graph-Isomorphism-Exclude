module

public import GITheory.Group.Composition

@[expose] public section

/-!
# Weights on simple groups

An exact sequence with a simple quotient gives one step of a
composition series. We keep the injection into the ambient group
explicit, so an isomorphic copy of a kernel can be used directly.
The score takes values in any additive commutative monoid.
-/

namespace GI.Height

universe u

structure Weight (A : Type*) where
  get : (G : Type u) → [Group G] → A
  congr : ∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → get G = get H

namespace Weight

variable {A : Type*} [AddCommMonoid A] (w : Weight.{u} A)

/-- A composition series realizing the stated total. -/
inductive Tally : (G : Type u) → [Group G] → A → Prop
  | nil (G : Type u) [Group G] [Subsingleton G] : Tally G 0
  | step {G H T : Type u} [Group G] [Group H] [Group T] [IsSimpleGroup T]
      (i : H →* G) (p : G →* T) (hi : Function.Injective i) (hp : Function.Surjective p)
      (he : i.range = p.ker) {a : A} (rest : Tally H a) : Tally G (a + w.get T)

variable {G H T U : Type u} [Group G] [Group H] [Group T] [Group U]

theorem exists_tally (G : Type u) [Group G] [Finite G] : ∃ a, w.Tally G a := by
  obtain ⟨d⟩ := CompositionChain.exists_for G
  clear ‹Finite G›
  induction d with
  | trivial => exact ⟨_,.nil _⟩
  | step N c ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.step N.subtype (QuotientGroup.mk' N) N.subtype_injective
      (QuotientGroup.mk'_surjective N) (N.subtype_range.trans (QuotientGroup.ker_mk' N).symm) h⟩

variable {w} {a : A}

theorem Tally.transport (h : w.Tally G a) (e : G ≃* H) : w.Tally H a := by
  cases h with
  | nil =>
    have : Subsingleton H := e.symm.injective.subsingleton
    exact .nil _
  | step i p hi hp he rest =>
    apply Tally.step (e.toMonoidHom.comp i) (p.comp e.symm.toMonoidHom)
      (e.injective.comp hi) (hp.comp e.symm.surjective) _ rest
    rw [MonoidHom.range_comp,he]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact MonoidHom.mem_ker.mpr (by simpa using MonoidHom.mem_ker.mp hy)
    intro hx
    exact ⟨e.symm x,hx,e.apply_symm_apply x⟩

theorem Tally.zero [Subsingleton G] (h : w.Tally G a) : a = 0 := by
  cases h with
  | nil => rfl
  | step _ _ _ hp =>
    obtain ⟨x,y,he⟩ := hp.nontrivial
    exact (he (Subsingleton.elim x y)).elim

end Weight

variable {G T U : Type*} [Group G] [Group T] [Group U]

theorem kernel_maximal [IsSimpleGroup T] [Nontrivial U]
    (p : G →* T) (q : G →* U) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h : p.ker ≤ q.ker) : p.ker = q.ker := by
  rcases (q.normal_ker.map p hp).eq_bot_or_eq_top with he|he
  · exact le_antisymm h (q.ker.map_eq_bot_iff.mp he)
  have ht := Subgroup.comap_map_eq p q.ker
  rw [he,Subgroup.comap_top,sup_eq_left.mpr h] at ht
  obtain ⟨u,hu⟩ := exists_ne (1 : U)
  obtain ⟨x,rfl⟩ := hq u
  exact (hu (MonoidHom.mem_ker.mp (ht ▸ Subgroup.mem_top x))).elim

theorem independent [IsSimpleGroup U] (p : G →* T) (q : G →* U) (hq : Function.Surjective q)
    (h : ¬ p.ker ≤ q.ker) : Function.Surjective (q.comp p.ker.subtype) := by
  rw [← MonoidHom.range_eq_top,MonoidHom.range_comp,Subgroup.subtype_range]
  exact (p.normal_ker.map q hq).eq_bot_or_eq_top.resolve_left (mt p.ker.map_eq_bot_iff.mp h)

end GI.Height
