module

public import GITheory.LogSquared.Classical.Walk
public import GITheory.LogSquared.Classical.Split

@[expose] public section

/-!
# A deterministic table for the linear lift

The section is used solely in correctness. Each raw entry is an
evaluation of the supplied projective action. The first-coordinate
search on commutators reconstructs the entire second coordinate.
-/

namespace GI.LogSquared.Classical.Natural
open GI.FiniteAlgebra Words
open scoped commutatorElement

variable {K G J V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group G] [Group J] (Q : ProjectiveRight K J V) (π : G →* J)

def raw (g : G) : V ≃ₗ[K] V := Q.act (π g)⁻¹

def representative (g : G) : pullback Q π :=
  ⟨(g,raw Q π g),⟨1,fun x => by simp [raw]⟩⟩

def second : pullback Q π →* (V ≃ₗ[K] V) :=
  (MonoidHom.snd _ _).comp (pullback Q π).subtype

theorem corrected {σ : G →* pullback Q π} (hs : ∀ g, forget Q π (σ g) = g) :
    Correct (raw Q π) ((second Q π).comp σ) := by
  intro x y
  have e := congrArg (second Q π)
    (recover (forget Q π) (central Q π) σ hs (representative Q π) (fun _ => rfl) x y)
  rw [map_commutatorElement] at e
  exact e

variable [Fintype G] [DecidableEq G]

def reconstruct (s : List G) : List (G × (V ≃ₗ[K] V)) :=
  values (raw Q π) s

theorem reconstruct_spec [Group.IsPerfect G] (hs : Splits Q π)
    (s : List G) (hall : ∀ g, g ∈ s) :
    ∃ ρ : G →* (V ≃ₗ[K] V), (∀ g, Align Q π g (ρ g)) ∧
      (∀ g B, (g,B) ∈ reconstruct Q π s ↔ B = ρ g) ∧
      ((reconstruct Q π s).map Prod.fst).Nodup ∧
      (reconstruct Q π s).length ≤ Fintype.card G := by
  obtain ⟨σ,hσ⟩ := hs
  refine ⟨(second Q π).comp σ,?_,lookup (corrected Q π hσ) hall,
    values_nodup _ _,values_length _ _⟩
  intro g
  have e : (σ g).val.1 = g := hσ g
  have he : Align Q π (σ g).val.1 ((second Q π) (σ g)) := (σ g).property
  rw [e] at he
  exact he

end GI.LogSquared.Classical.Natural
