module

public import GIReduce.LogSquared.Positions.TreeDualDetectNest

@[expose] public section

/-! # The double-closure scan is exact on mutually commuting components -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
open Function Subgroup GI.RadicalFree GI.LogSquared.Models
open scoped _root_.Classical
variable {G H : Type} [Group G] [Group H] {b : ℕ}

variable {I : Type} {E : Subgroup G} [E.Normal] {A : I → Subgroup G}

structure Components (b : ℕ) (E : Subgroup G) [E.Normal] (A : I → Subgroup G) : Prop where
  small : Small b (G ⧸ E)
  span : (⨆ i, A i) = E
  size : ∀ i, Large b (A i)
  disjoint : ∀ i j, i ≠ j → A i ≤ centralizer (A j : Set G)

namespace Components
variable (c : Components b E A)
include c

theorem sub (i : I) : A i ≤ E := (le_iSup A i).trans c.span.le

theorem invariant (i : I) : E ≤ normalizer (A i : Set G) := by
  apply c.span.ge.trans
  apply iSup_le
  intro j
  by_cases e : j = i
  · rw [e]
    exact (A i).le_normalizer
  exact (c.disjoint j i e).trans (centralizer_le_normalizer _)

variable [Finite G]

theorem distinct : Injective A := by
  intro i j h
  by_contra he
  apply (c.size i).moves
  have e := c.disjoint i j he
  rwa [← h] at e

theorem hit (x : G) (u : Large b (twice x)) : ∃ i, twice x = A i := by
  have d := u.inside c.small
  have w : ∃ i, ¬ A i ≤ centralizer (twice x : Set G) := by
    by_contra! hc
    exact u.moves (d.trans (c.span.ge.trans (iSup_le hc)))
  obtain ⟨i,h⟩ := w
  have a := (nest (d (self x))).trans (c.invariant i)
  have e := touch (c.size i) a h
  exact ⟨i,le_antisymm (u.absorb ((e.trans (under x)).trans (normal x))
    ((under x).trans a) (mt le_centralizer_iff.mpr h)) e⟩

theorem found (i : I) : ∃ x, twice x = A i := by
  have h : ∃ x ∈ A i, ¬ A i ≤ centralizer (twice x : Set G) := by
    by_contra! he
    apply (c.size i).moves
    intro y hy
    exact mem_centralizer_iff.mpr fun x hx =>
      mem_centralizer_iff.mp (he x hx hy) x (self x)
  obtain ⟨x,hx,w⟩ := h
  have n := (nest (c.sub i hx)).trans (c.invariant i)
  exact ⟨x,le_antisymm (bound hx n) (touch (c.size i) n w)⟩

end Components

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
end
