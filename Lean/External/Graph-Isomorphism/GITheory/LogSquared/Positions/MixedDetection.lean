module

public import GITheory.LogSquared.Positions.MixedPoints

@[expose] public section

/-!
# From single-summand vectors to support control for arbitrary subgroup actions
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Mixed
open Named Movement Module GI.Position GI.Position.WreathAction
variable {G D X U : Type} [Group G] [Group U] [Fintype D] [Fintype X]
    (L : Named G D) (f : G →* Wreath U X) {s : ℕ}

/-- On each module the test vectors are supported in a single position.
The projections outside that module can be zero. The test for a moving
position also sees a nonidentity local arrow at a fixed position. -/
structure Fibers (s : ℕ) where
  project : ∀ i, X → Module.End (L.E i) (L.V i)
  pure : ∀ i, Set (L.V i)
  total : ∀ i, Submodule.span (L.E i) (pure i) = ⊤
  small : ∀ i, Nat.card (pure i) ≤ 2^s
  stable : ∀ i g, ∀ v ∈ pure i, (L.action i).act g v ∈ pure i
  single : ∀ i, ∀ v ∈ pure i, (touched (project i) v).card ≤ 1
  detects : ∀ g x, g ∉ idle f x →
    ∃ i, ∃ v ∈ pure i, project i x ((L.action i).act g v) ≠ project i x v

namespace Fibers
variable {L f} (B : Fibers L f s) (H : Subgroup G)

def read (i : D) (x : X) :=
  (B.project i x).comp (differences (L.action i) H).subtype

open scoped Classical in
def seen (i : D) := Finset.univ.filter (fun x =>
  ∃ v, B.read H i x v ≠ 0 ∧ (touched (B.read H i) v).card ≤ 2)

open scoped Classical in
theorem covered :
    (slots f).support H ⊆ Finset.univ.biUnion (B.seen H) := by
  classical
  intro x hx
  have hn : ¬ H ≤ idle f x := ((slots f).mem_support.mp hx)
  obtain ⟨g,hg,hx⟩ := Set.not_subset.mp hn
  obtain ⟨i,v,hv,he⟩ := B.detects g x hx
  let w := (L.action i).act g v
  let y : differences (L.action i) H := ⟨w-v,difference _ _ hg v⟩
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,y,?_,?_⟩⟩
  · change B.project i x (w-v) ≠ 0
    rw [map_sub,sub_ne_zero]
    exact he
  have h : touched (B.read H i) y ⊆ touched (B.project i) w ∪ touched (B.project i) v := by
    intro z hz
    have hn : B.project i z (w-v) ≠ 0 := (Finset.mem_filter.mp hz).2
    by_contra h
    simp only [touched,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
      not_or,not_not] at h
    exact hn (by rw [map_sub,h.1,h.2,sub_zero])
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (B.single _ _ (B.stable _ _ _ hv)) (B.single _ _ hv)))

end Fibers
end Mixed

end GI.LogSquared.Positions
end

