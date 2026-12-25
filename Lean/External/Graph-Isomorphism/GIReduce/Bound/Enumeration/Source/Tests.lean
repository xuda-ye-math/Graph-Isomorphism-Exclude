module

public import GIReduce.Bound.Enumeration.Source.Difference
public import GIReduce.Bound.Enumeration.Source.Detection

@[expose] public section

/-!
# Operator tests for a family of independent simple images

For one factor use the elements of its matrix algebra that are moved
by the action. A difference can be taken on that coordinate alone and
can itself be chosen to remain a test.
-/

namespace GI.Vector.Source.FactorTests

open GI.FiniteAlgebra Module

variable {p : ℕ} [Fact p.Prime] {I G V : Type} [Group G]
    [AddCommGroup V] [Module (ZMod p) V] {T : I → Type} [∀ i, Group (T i)]
    {A : I → Type} [∀ i, Ring (A i)]
    (ρ : LinearRight (ZMod p) G V) (f : G →* ∀ i, T i)
    (φ : ∀ i, A i →+* End (ZMod p) V)

structure Actions : Prop where
  commute : ∀ i j, i ≠ j → ∀ x y, φ i x * φ j y = φ j y * φ i x
  stable : ∀ i g x, x ∈ (φ i).range → ρ.onEnd.act g x ∈ (φ i).range
  kernel : ∀ i g, f g i = 1 → ∀ x, x ∈ (φ i).range → ρ.onEnd.act g x = x
  moves : ∀ i, ∃ x ∈ (φ i).range, ∃ g, ρ.onEnd.act g x ≠ x

def localTest (i : I) : Set (End (ZMod p) V) :=
  {x | x ∈ (φ i).range ∧ ∃ g, ρ.onEnd.act g x ≠ x}

theorem local_nonzero {i : I} {x : End (ZMod p) V} (h : x ∈ localTest ρ φ i) : x ≠ 0 := by
  obtain ⟨g,hg⟩ := h.2
  exact fun h0 => hg (by rw [h0,map_zero])

variable {ρ f φ} (a : Actions ρ f φ) (hf : Function.Surjective f)
    [∀ i, Group.IsPerfect (T i)]

include hf a in
theorem local_difference (i : I) {x : End (ZMod p) V} (hx : x ∈ localTest ρ φ i) :
    ∃ g ∈ isolated f i, ρ.onEnd.act g x - x ∈ localTest ρ φ i := by
  have hker (g) (h : coordinate f i g = 1) := a.kernel i g h x hx.1
  obtain ⟨g,h,hm⟩ := moved_difference ρ.onEnd (coordinate f i) x hker (coordinate_onto i hf) hx.2
  obtain ⟨u,hu,he⟩ := one_coordinate i hf (f g i)
  refine ⟨u,hu, (φ i).range.sub_mem (a.stable i u x hx.1) hx.1, h, ?_⟩
  rwa [agree ρ.onEnd (coordinate f i) x hker (g := u) (h := g) he]

structure Tests (ρ : LinearRight (ZMod p) G V) (f : G →* ∀ i, T i)
    (φ : ∀ i, A i →+* End (ZMod p) V) (s : Finset I) where
  tests : Set (End (ZMod p) V)
  exists_test : tests.Nonempty
  nonzero : ∀ x ∈ tests, x ≠ 0
  commute : ∀ j, j ∉ s → ∀ a x, x ∈ tests → φ j a * x = x * φ j a
  fixed : ∀ g, (∀ j ∈ s, f g j = 1) → ∀ x ∈ tests, ρ.onEnd.act g x = x
  difference : ∀ j ∈ s, ∀ x ∈ tests, ∃ g ∈ isolated f j, ρ.onEnd.act g x - x ∈ tests

end GI.Vector.Source.FactorTests
