module

public import GIReduce.Bound.LogSquared.CoreSearch.Bounds
public import GITheory.Table.Fixed.Coordinates.Orbit

@[expose] public section

/-!
# An equality test on representatives suffices to price the stopped search
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.CoreSearch
open GI.Tables.Fixed GI.Sift

variable {H X : Type} [Group H] (ρ : RightAction H X) (x : X)
    (test : ∀ g h, Decidable (ρ.act x g = ρ.act x h)) (s : List H) (fuel : ℕ)

def orbit : Scan H :=
  letI := OrbitTest.equality ρ x test
  walk (OrbitTest.action ρ x) (OrbitTest.start ρ x) s fuel [1]

theorem orbit_order :
    (orbit ρ x test s fuel).reps = OrbitTest.reps ρ x test s fuel := by
  let _ := OrbitTest.equality ρ x test
  have h := ordered (OrbitTest.action ρ x) (OrbitTest.start ρ x) s fuel 0
  rw [Nat.zero_add] at h
  exact h

theorem orbit_width [Finite H] :
    (OrbitTest.reps ρ x test s fuel).length ≤ Nat.card (Set.range (ρ.act x)) := by
  let _ := OrbitTest.equality ρ x test
  let Y := Set.range (ρ.act x)
  let f (i : Y) := (OrbitTest.action ρ x).act (OrbitTest.start ρ x) i.property.choose
  have h := reached_bound (OrbitTest.action ρ x) (OrbitTest.start ρ x) s f (by
    intro g _
    refine ⟨⟨_,g,rfl⟩,OrbitTest.value_injective ρ x ?_⟩
    unfold f
    rw [OrbitTest.value_act,OrbitTest.value_act]
    exact (show ρ.act x g ∈ Set.range (ρ.act x) from ⟨g,rfl⟩).choose_spec) fuel
  rw [reached_card] at h
  exact h

theorem orbit_price [Finite H] :
    let z := orbit ρ x test s fuel
    max z.rounds z.peak ≤ Nat.card (Set.range (ρ.act x)) := by
  let _ := OrbitTest.equality ρ x test
  have h := initial_bounds (OrbitTest.action ρ x) (OrbitTest.start ρ x) s fuel
  exact (max_le h.1 h.2).trans (orbit_width ρ x test s fuel)

end GI.LogSquared.Wide.CoreSearch
