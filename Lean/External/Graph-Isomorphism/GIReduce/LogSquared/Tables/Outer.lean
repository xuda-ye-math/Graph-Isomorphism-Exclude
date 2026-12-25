module

public import GIReduce.LogSquared.Tables.Trial

@[expose] public section

/-!
# Recombination over the transitive normal image

No normality is needed once the outer action and its stabilizer
presentation have been given. The full union is a coset or empty
by the rectangle law on the original table.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)

variable {E : ℕ} {a : Fin m}
variable (P : Plan μ ρ σ a B E) (c : Cells G n) (u : G) (f : Reply I)

def solve : Solver I (Answer G) :=
  (Collect.fill none (trial R hg rels hr P c) (List.finRange m)).bind fun y =>
    .done (shrink R (GeneratorCoset.merge ((List.finRange m).map y)))

theorem solve_trace (hb : 1 ≤ B) :
    Budget B s (m*(n^2 + E^3)) f (solve R hg rels hr P c) := by
  rw [Budget,solve,Query.requests_bind,Query.requests,List.append_nil,Collect.requests]
  constructor
  · refine (Query.flatMap_length_le _ _ (n^2 + E^3) ?_).trans (by rw [List.length_finRange])
    exact fun j _ => (trial_budget R hg rels hr P c f j hb).1
  intro z hz
  obtain ⟨j,_,hz⟩ := List.mem_flatMap.mp hz
  exact (trial_budget R hg rels hr P c f j hb).2 z hz

theorem solve_size : Compact s ((solve R hg rels hr P c).run f) := by
  rw [solve,Query.run_bind,Query.run]
  exact shrink_compact _ _

theorem solve_exact (hc : Rectangle (entries c)) (hv : Row.Rows μ.ker c)
    (h : Valid f (solve R hg rels hr P c)) :
    Exact ((solve R hg rels hr P c).run f) (Matches ρ (entries c)) := by
  let y := (Collect.fill none (trial R hg rels hr P c) (List.finRange m)).run f
  rw [Valid,solve,Query.requests_bind,Query.requests,List.append_nil,Collect.requests] at h
  have hy (j : Fin m) : (GeneratorCoset.interpret (y j)).solutions =
      Matches ρ (entries c) ∩ {g | σ.act a g = j} := by
    unfold y
    rw [Collect.at_index _ _ _ _ (List.mem_finRange j)]
    exact trial_exact R hg rels hr P c f j hc hv (fun z hz =>
      h z (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,hz⟩))
  have hu : (⋃ x ∈ (List.finRange m).map y, (GeneratorCoset.interpret x).solutions) =
      Matches ρ (entries c) := by
    ext g
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨hmem,hg⟩ := Set.mem_iUnion.mp hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hmem
      rw [hy] at hg
      exact hg.1
    intro hg
    refine ⟨y (σ.act a g),Set.mem_iUnion.mpr ⟨List.mem_map_of_mem (List.mem_finRange _),?_⟩⟩
    rw [hy]
    exact ⟨hg,rfl⟩
  rw [solve,Query.run_bind,Query.run,Exact,shrink_exact]
  exact (GeneratorCoset.merge_correct _ (hu.symm ▸ rectangle_matches ρ hc)).trans hu

end GI.LogSquared.Star
