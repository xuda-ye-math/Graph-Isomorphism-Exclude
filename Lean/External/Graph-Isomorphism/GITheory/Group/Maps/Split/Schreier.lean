module

public import GITheory.Group.Maps.Split.Orbit

@[expose] public section

/-!
# Split pairs in Schreier lists

Appending a pure left letter to a right-domain orbit representative
does not change its right image. The Schreier correction then has
trivial right coordinate. A graph letter gives another graph pair.
-/

namespace GI.Paired.Split

open GI.Sift

variable {G H X Y : Type*} [Group G] [Group H] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] (ρ : RightAction G X) (σ : RightAction H Y)
  (y : Y) {f : H →* G} {s : List (G × H)} {p : G × H}

theorem graph_residual (hs : Split f s) (hp : p.1 = f p.2) :
    let r := residual (action ρ σ) (.inr y) (orbitReps (action ρ σ) (.inr y) s) p
    r.1 = f r.2 :=
  graph_mul hp (graph_inv (hs.graph_representative ρ σ y p))

theorem split_residual (hs : Split f s) (hp : p.1 = f p.2 ∨ p.2 = 1) :
    let r := residual (action ρ σ) (.inr y) (orbitReps (action ρ σ) (.inr y) s) p
    r.1 = f r.2 ∨ r.2 = 1 := by
  rcases hp with h | h
  · exact Or.inl (hs.graph_residual ρ σ y h)
  have he : (action ρ σ).act (.inr y) p = .inr y := by
    change Sum.inr (σ.act y p.2) = Sum.inr y
    rw [h,σ.act_one]
  right
  rw [residual,representative_fixed _ _ _ he,inv_one,mul_one]
  exact h

theorem representative_self
    (hp : p ∈ orbitReps (action ρ σ) (.inr y) s) :
    representative (action ρ σ) (.inr y) (orbitReps (action ρ σ) (.inr y) s) p = p := by
  apply List.inj_on_of_nodup_map (stages_nodup (action ρ σ) (.inr y) s (Fintype.card (X ⊕ Y)))
    (representative_mem _ _ (orbitReps_one _ _ _) _) hp
  exact representative_image _ _ ⟨p,hp,rfl⟩

theorem stabilizer_split (hs : Split f s) :
    Split f (stabilizerList (action ρ σ) (.inr y) s) := by
  intro q hq
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hq
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  rcases hs.letters_split ha with he | he
  · exact Or.inl (hs.graph_residual ρ σ y (graph_mul (hs.graph_orbit ρ σ y hr) he))
  right
  have hact : (action ρ σ).act (.inr y) (r*a) = (action ρ σ).act (.inr y) r := by
    change Sum.inr (σ.act y (r.2 * a.2)) = Sum.inr (σ.act y r.2)
    rw [he,mul_one]
  rw [residual,representative_congr _ _ _ hact,representative_self ρ σ y hr]
  change r.2 * a.2 * r.2⁻¹ = 1
  rw [he,mul_one,mul_inv_cancel]

end GI.Paired.Split
