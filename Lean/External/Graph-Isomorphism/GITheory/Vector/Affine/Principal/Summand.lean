module

public import GITheory.Vector.Affine.Principal.FieldAction
public import GITheory.Algebra.Finite.Solvable.Ranges

@[expose] public section

/-!
# Restriction to an idempotent summand

A nonzero vector generates a simple representation under the full group.
Projecting its orbit onto the chosen summand discards every translate
outside the label stabilizer. This proves simplicity on the summand and
transitivity on the labels without choosing a decomposition basis.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

open Solvable

theorem orbit_forces (hs : ρ.Simple) {v : V} (hv : v ≠ 0) (U : Submodule F V)
    (hu : ∀ g, ρ.act g v ∈ U) : U = ⊤ := by
  let S := Set.range (fun g => ρ.act g v)
  have hn : Submodule.span F S ≠ ⊥ := by
    intro he
    have hm : ρ.act 1 v ∈ Submodule.span F S := Submodule.subset_span (Set.mem_range_self 1)
    rw [he,ρ.act_one] at hm
    exact hv hm
  have ht : Submodule.span F S = ⊤ := by
    refine (hs _ ?_).resolve_left hn
    intro g
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨k*g,ρ.act_mul k g v⟩
  exact top_unique (ht.ge.trans (Submodule.span_le.mpr (by
    rintro _ ⟨g,rfl⟩
    exact hu g)))

variable {B : Subalgebra F (End F V)} (h : ρ.Normalizes B) (b : Label B)

theorem part_move_mem (g : G) {v : V} (hv : v ∈ part b) :
    ρ.act g v ∈ part ((ρ.onLabels h).act b g) := by
  rw [part,← ρ.move_range h]
  exact ⟨v,hv,rfl⟩

theorem labels_transitive (hs : ρ.Simple) : (ρ.onLabels h).Transitive := by
  intro i j
  by_contra hn
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (part_nonzero i)
  have he := ρ.orbit_forces hs hne j.val.val.ker (fun g =>
    part_killed (fun e => hn ⟨g,e.symm⟩) (ρ.part_move_mem h i g hv))
  exact j.property.2.2.1 (Subtype.ext (LinearMap.ker_eq_top.mp he))

theorem simple_part (hs : ρ.Simple) {H : Subgroup G}
    (hh : H = (ρ.onLabels h).stabilizer b)
    (τ : LinearRight F H (part b)) (hτ : ∀ g v, (τ.act g v).val = ρ.act g.val v.val) :
    τ.Simple := by
  intro U hu
  by_cases he : U = ⊥
  · exact Or.inl he
  right
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  let P := b.val.val.rangeRestrict
  have hp (w : part b) : P w.val = w := Subtype.ext (part_fixed b w.property)
  have ht : U.comap P = ⊤ := by
    apply ρ.orbit_forces hs (show v.val ≠ 0 from fun e => hne (Subtype.ext e))
    intro g
    change P (ρ.act g v.val) ∈ U
    by_cases hg : g ∈ H
    · rw [← hτ ⟨g,hg⟩, hp]
      exact hu ⟨g,hg⟩ ⟨v,hv,rfl⟩
    · have hl : (ρ.onLabels h).act b g ≠ b := fun e => hg (hh.ge e)
      have hz : P (ρ.act g v.val) = 0 := Subtype.ext
        (part_killed hl.symm (ρ.part_move_mem h b g v.property))
      rw [hz]
      exact U.zero_mem
  refine top_unique (fun w _ => ?_)
  have hw : P w.val ∈ U := ht.ge (Submodule.mem_top (x := w.val))
  rwa [hp] at hw

end GI.FiniteAlgebra.LinearRight
