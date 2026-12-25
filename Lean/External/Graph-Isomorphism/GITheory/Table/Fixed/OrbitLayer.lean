module

public import GITheory.Table.Block.Numbering
public import GITheory.Group.Simple.Orbits

@[expose] public section

/-!
# One layer of orbits in a fixed normal series

Orbit testing uses a supplied list of generators. The parent classes are
numbered by their first occurrences. The parent action kills the upper
subgroup, which is the invariant needed by the next stage.
-/

namespace GI.Tables.Fixed

open GI.Sift

variable {G : Type} [Group G] {n : ℕ} {U : Subgroup G} {ρ : RightAction G (Fin n)}

structure OrbitLayer (ρ : RightAction G (Fin n)) (U : Subgroup G) where
  count : ℕ
  action : RightAction G (Fin count)
  layer : Layer ρ action
  same : ∀ i j, layer.parent i = layer.parent j ↔ ∃ g ∈ U, ρ.act i g = j

namespace OrbitLayer

variable (p : OrbitLayer ρ U)

theorem count_le : p.count ≤ n := p.layer.parent_count

theorem count_pos (h : 1 ≤ n) : 1 ≤ p.count :=
  lt_of_le_of_lt (Nat.zero_le _) (p.layer.parent ⟨0,h⟩).isLt

theorem kernel : U ≤ p.action.toPerm.ker := by
  intro g hg
  apply (p.action.ker_iff_fixed _).mpr
  intro a
  obtain ⟨x, rfl⟩ := p.layer.covers a
  rw [← p.layer.respects]
  exact ((p.same _ _).mpr ⟨g, hg, rfl⟩).symm

def child (a : Fin p.count) :=
  (p.layer.children a).atRow ⟨0, p.layer.positive a⟩

theorem child_parent (a : Fin p.count) : p.layer.parent (p.child a) = a :=
  p.layer.parent_at _ _

theorem child_iff (a : Fin p.count) (x : Fin n) :
    p.layer.parent x = a ↔ ∃ g ∈ U, ρ.act (p.child a) g = x := by
  rw [← p.same, p.child_parent, eq_comm]

variable (ρ : RightAction G (Fin n)) (s : List G) (hs : listGroup s = U)

include hs in
theorem orbit_iff (x y : Fin n) :
    y ∈ (orbitReps ρ x s).map (ρ.act x) ↔ (ρ.orbitPartition U).r x y := by
  rw [List.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hs ▸ orbitReps_inside ρ x s _ hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact orbitReps_complete ρ x s (hs.symm ▸ hg)

abbrev test : DecidableRel (ρ.orbitPartition U).r :=
  fun x y => decidable_of_iff _ (orbit_iff ρ s hs x y)

def build [U.Normal] : OrbitLayer ρ U :=
  letI := test ρ s hs
  ⟨_, _, BlockIndex.layer _ ρ (ρ.orbit_invariant U), BlockIndex.index_eq _⟩

end OrbitLayer

end GI.Tables.Fixed
