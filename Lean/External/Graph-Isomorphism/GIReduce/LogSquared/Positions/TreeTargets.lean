module

public import GIReduce.LogSquared.Positions.TreeRowSchedule
public import Mathlib.Data.List.Flatten

@[expose] public section

/-!
# The execution preserves the multiplicity and order of the row pair roster
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {G I : Type} [Group G] (W : RightAction G I)

namespace Schedule
variable {W} (D : Schedule W) [DecidableEq I]

def endpoints (W : RightAction G I) (p : I × G) := (p.1,W.act p.1 p.2)

theorem targets : (D.asks.map (endpoints W)).Sublist (D.rows ×ˢ D.rows) := by
  unfold asks
  generalize D.rows ×ˢ D.rows = l
  induction l with
  | nil => exact .slnil
  | cons p l ih =>
    rw [List.filterMap_cons]
    cases h : D.shift p.1 p.2 with
    | none => exact .cons _ ih
    | some t =>
      have he : endpoints W (p.1,t) = p := Prod.ext rfl (D.shift_ok h)
      simp only [Option.map_some,List.map_cons,he]
      exact .cons_cons _ ih

end Schedule
end Batch

end Mixed
end GI.LogSquared.Positions
end

