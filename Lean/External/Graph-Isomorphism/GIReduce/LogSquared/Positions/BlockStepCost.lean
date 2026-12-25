module

public import GIReduce.LogSquared.Positions.BlockFactory

@[expose] public section

/-!
# The actual request dimensions for one successful outer step
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module
variable {A Z : Type} [Ring A] [AddCommGroup Z] [Module A Z]
    {C B X Y : Submodule A Z}

variable {k G : Type} [Field k] [Group G] [Module k Z]

namespace Cover
variable (U : Cover A k G Z) [Algebra k A] [IsScalarTower k A Z]

variable (x y : Z)
open GI.FiniteAlgebra.Transport

open Coupling FrameTree.Levels
variable [FiniteDimensional k Z]

namespace Factory
variable {U x y} {b : ℕ} (D : U.Factory x y b) (f : ∀ q, D.Answer q)

theorem tag_trace (t : U.Ticket x y) (xs : List (D.present t).Job) :
    (xs.flatMap (fun i => (D.tag t i).requests f)).map D.dim =
      xs.map (D.present t).dim := by
  induction xs with
  | nil => rfl
  | cons q l ih =>
    rw [List.flatMap_cons,List.map_append,ih]
    rfl

variable [Finite G]

theorem step_trace (t : U.Ticket x y) :
    ((D.step t).requests f).map D.dim =
      (((D.present t).plan (D.intersect t)).requests
        (Query.induced (D.tag t) f)).map (D.present t).dim := by
  simp only [step,Query.requests_bind,Query.requests,List.append_nil]
  rw [Query.requests_substitute,D.tag_trace]

theorem step_price (t : U.Ticket x y) :
    let ds := ((D.step t).requests f).map D.dim
    squares ds ≤ (b+4)*(gradeDim A Z k t.depth)^2 ∧
      ∀ n ∈ ds, n ≤ finrank k Z := by
  dsimp only
  rw [D.step_trace]
  obtain ⟨hs,hn⟩ := (D.present t).price (D.intersect t) (Query.induced (D.tag t) f)
  rw [t.input_width] at hs
  exact ⟨hs,fun n he => (hn n he).trans t.input_room⟩

end Factory

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

