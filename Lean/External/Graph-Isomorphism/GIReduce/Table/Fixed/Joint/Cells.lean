module

public import GIReduce.Table.Fixed.Joint.Image

@[expose] public section

/-!
# Full preimages of actual table cells

Lift the representative and every generator through the projection and
include its complete kernel. Recompression is on the faithful domain
of the joint group. Projecting the final answer recovers exactly the
original matches, even when the row action has a kernel.
-/

namespace GI.Tables.Fixed.Projection

open GI.Faithful

variable {H J : Type} [Group H] [Group J] {d s b k : ℕ}
    (D : Projection d s b J H)

def pull (a : Answer H) : Answer J :=
  shrink D.base (a.map (GeneratorCoset.lift D.lift D.kernel))

theorem pull_exact (a : Answer H) :
    Exact (D.pull a) (D.project ⁻¹' (GeneratorCoset.interpret a).solutions) := by
  rw [Exact,pull,shrink_exact]
  cases a with
  | none => rfl
  | some z =>
    exact GeneratorCoset.lift_correct _ _ _ z D.kernel_exact (fun y _ => D.lift_exact y)
      (fun y _ => D.onto y)

def cells (a : Cells H k) : Cells J k := fun i j => D.pull (a i j)

theorem compact (a : Cells H k) : SmallCells s (D.cells a) :=
  fun _ _ => shrink_compact _ _

theorem entry (a : Cells H k) (i j : Fin k) (g : J) :
    g ∈ entries (D.cells a) i j ↔ D.project g ∈ entries a i j := by
  unfold entries cells
  rw [show _ = _ from D.pull_exact (a i j)]
  rfl

variable (τ : RightAction H (Fin k)) (a : Cells H k)

theorem compatible (hc : Compatible τ (entries a)) :
    Compatible (τ.comap D.project) (entries (D.cells a)) where
  moves i j g hg := hc.moves ((D.entry a i j g).mp hg)
  ternary := by
    intro i i' j j' g h z hg hh hz
    rw [D.entry,map_mul,map_mul,map_inv]
    exact hc.ternary ((D.entry a _ _ _).mp hg)
      ((D.entry a _ _ _).mp hh) ((D.entry a _ _ _).mp hz)

theorem matches_eq :
    Matches (τ.comap D.project) (entries (D.cells a)) =
      D.project ⁻¹' Matches τ (entries a) := by
  ext g
  exact forall_congr' fun i => D.entry a i (τ.act i (D.project g)) g

def descend (z : Answer J) : Answer H := z.map (GeneratorCoset.project D.project)

theorem descend_exact {z : Answer J}
    (hz : Exact z (Matches (τ.comap D.project) (entries (D.cells a)))) :
    Exact (D.descend z) (Matches τ (entries a)) := by
  rw [Exact,descend,projected_solutions,show _ = _ from hz,D.matches_eq,Set.image_preimage_eq _ D.onto]

theorem transitive (i : Fin k) (ht : ∀ j, ∃ g, τ.act i g = j) :
    ∀ j, ∃ g, (τ.comap D.project).act i g = j := by
  intro j
  obtain ⟨y,rfl⟩ := ht j
  obtain ⟨g,rfl⟩ := D.onto y
  exact ⟨g,rfl⟩

end GI.Tables.Fixed.Projection
