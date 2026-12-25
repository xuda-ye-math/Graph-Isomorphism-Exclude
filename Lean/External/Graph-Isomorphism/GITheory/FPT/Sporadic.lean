module

public import GITheory.FPT.Classification
public import GITheory.Group.Semisimple.Alternatives

import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.BabyMonster
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Conway.One
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Conway.Three
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Conway.Two
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Fischer.TwentyFour
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Fischer.TwentyThree
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Fischer.TwentyTwo
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.HaradaNorton
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Held
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.HigmanSims
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.Four
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.One.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.Three
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.Two
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Lyons
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyThree
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.McLaughlin
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Monster
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.ONan
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Rudvalis
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Suzuki
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Thompson

@[expose] public section

/-!
# Fixed sporadic presentations

Two different arguments are useful. The maximum of the twenty-six cardinalities
is a single natural constant, even without a prior proof that each presentation
defines a finite group. Separately, the numbers of generators are checked directly
on the explicit presentations. That second argument needs no cardinal estimate.
-/

namespace GI.CFSG

open Simple

/-- A proof constant. It is never evaluated by a graph algorithm. -/
noncomputable def sporadicOrder : ℕ :=
  Finset.univ.sup fun i : TauCeti.SporadicName => Nat.card i.Group

theorem sporadicOrder_ge (i : TauCeti.SporadicName) :
    Nat.card i.Group ≤ sporadicOrder :=
  Finset.le_sup (f := fun j : TauCeti.SporadicName => Nat.card j.Group) (Finset.mem_univ i)

variable {T : Type} [Group T]

/-- If a presentation were infinite its `Nat.card` would be zero. Such a presentation
cannot be the one isomorphic to a finite group. -/
theorem Sporadic.order (h : Sporadic T) : Nat.card T ≤ sporadicOrder := by
  obtain ⟨i, ⟨e⟩⟩ := h
  rw [Nat.card_congr e.toEquiv]
  exact sporadicOrder_ge i

/-- The largest generator count is attained by the Monster presentation. -/
theorem generatorCount_le (i : TauCeti.SporadicName) : i.presentation.generatorCount ≤ 12 := by
  cases i <;> decide +kernel

private theorem presentation_generators (P : TauCeti.GroupPresentation) :
    ∃ xs : List P.Group, listGroup xs = ⊤ ∧ xs.length = P.generatorCount := by
  let g : Fin P.generatorCount → P.Group := PresentedGroup.of
  refine ⟨(List.finRange _).map g, ?_, by simp⟩
  have he : {x | x ∈ (List.finRange _).map g} = Set.range g := by
    ext x
    simp [Set.mem_range]
  rw [listGroup, he]
  exact PresentedGroup.closure_range_of P.relatorSet

/-- Transfer the generators through the given isomorphism. -/
theorem Sporadic.generators (h : Sporadic T) :
    ∃ xs : List T, listGroup xs = ⊤ ∧ xs.length ≤ 12 := by
  obtain ⟨i, ⟨e⟩⟩ := h
  obtain ⟨xs, hg, hl⟩ := presentation_generators i.presentation
  refine ⟨xs.map e.symm.toMonoidHom, ?_, ?_⟩
  · rw [listGroup_map, hg, Subgroup.map_top_of_surjective _ e.symm.surjective]
  · rw [List.length_map, hl]
    exact generatorCount_le i

theorem Sporadic.aut_power [Finite T] (h : Sporadic T) :
    Nat.card (MulAut T) ≤ Nat.card T ^ 12 := by
  obtain ⟨xs, hg, hl⟩ := h.generators
  exact aut_generators xs hg hl

end GI.CFSG

