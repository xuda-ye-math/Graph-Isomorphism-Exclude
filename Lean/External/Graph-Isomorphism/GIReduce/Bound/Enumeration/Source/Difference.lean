module

public import GIReduce.Bound.Enumeration.Source.Isolate
public import GITheory.Algebra.Finite.Solvable.Conjugation
public import Mathlib.RingTheory.SimpleRing.Basic

@[expose] public section

/-!
# Nonzero products and differences of local tests

The annihilator of an operator commuting with a simple algebra is a
two-sided ideal in the algebra. A second difference detects motion on
a perfect quotient, since otherwise all first differences are additive.
-/

namespace GI.Vector.Source.FactorTests

open GI.FiniteAlgebra

theorem product_ne {A R : Type} [Ring A] [Ring R] [IsSimpleRing A] (φ : A →+* R)
    {x y : R} (ha : x ∈ φ.range) (hc : ∀ a, φ a * y = y * φ a)
    (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  obtain ⟨a,rfl⟩ := ha
  let U : Set A := {b | φ b * y = 0}
  let I := TwoSidedIdeal.mk' U
    (by show φ 0 * y = 0; rw [map_zero,zero_mul])
    (by
      intro b c hb hc'
      change φ b * y = 0 at hb
      change φ c * y = 0 at hc'
      show φ (b+c) * y = 0
      rw [map_add,add_mul,hb,hc',zero_add])
    (by
      intro b hb
      show φ (-b) * y = 0
      rw [map_neg,neg_mul,show φ b * y = 0 from hb,neg_zero])
    (by
      intro b c h
      show φ (b*c) * y = 0
      rw [map_mul,mul_assoc,show φ c * y = 0 from h,mul_zero])
    (by
      intro b c h
      show φ (b*c) * y = 0
      rw [map_mul,mul_assoc,hc,← mul_assoc,show φ b * y = 0 from h,zero_mul])
  have hm (b : A) : b ∈ I ↔ b ∈ U := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  intro h
  rcases eq_bot_or_eq_top I with hi|hi
  · have hu := (hm a).mpr h
    rw [hi,TwoSidedIdeal.mem_bot] at hu
    exact hx (hu ▸ map_zero φ)
  · have he : φ 1 * y = 0 := (hm 1).mp (hi.symm ▸ TwoSidedIdeal.mem_top A)
    exact hy (by simpa using he)

variable {F G V T : Type} [Field F] [Group G] [AddCommGroup V] [Module F V] [Group T]
    (ρ : LinearRight F G V) (f : G →* T) (x : V) (hk : ∀ g, f g = 1 → ρ.act g x = x)

include hk

theorem agree {g h : G} (he : f g = f h) : ρ.act g x = ρ.act h x := by
  have e := hk (g*h⁻¹) (by rw [map_mul,map_inv,he,mul_inv_cancel])
  rw [← inv_mul_cancel_right g h,ρ.act_mul,e]

theorem moved_difference [Group.IsPerfect T] (hf : Function.Surjective f)
    (hm : ∃ g, ρ.act g x ≠ x) : ∃ g h, ρ.act h (ρ.act g x - x) ≠ ρ.act g x - x := by
  by_contra bad
  have fixed (g h : G) : ρ.act h (ρ.act g x - x) = ρ.act g x - x :=
    by_contra fun hh => bad ⟨g,h,hh⟩
  let δ : G →* Multiplicative V := MonoidHom.mk' (fun g => Multiplicative.ofAdd (ρ.act g x - x))
    (by
      intro g h
      apply Multiplicative.toAdd.injective
      change ρ.act (g*h) x - x = (ρ.act g x - x) + (ρ.act h x - x)
      rw [ρ.act_mul,← fixed g h,map_sub,sub_add_sub_cancel])
  obtain ⟨g,hg⟩ := hm
  have htop : (commutator G).map f = ⊤ := by
    rw [commutator_def,Subgroup.map_commutator,Subgroup.map_top_of_surjective _ hf,
      ← commutator_def,Group.IsPerfect.commutator_eq_top]
  have h : f g ∈ (commutator G).map f := htop.symm ▸ Subgroup.mem_top _
  obtain ⟨a,ha,he⟩ := Subgroup.mem_map.mp h
  have hδ : δ a = 1 := Group.Abelianization.commutator_le_ker δ ha
  exact hg ((agree ρ f x hk he.symm).trans (sub_eq_zero.mp (congrArg Multiplicative.toAdd hδ)))

end GI.Vector.Source.FactorTests
