module

public import GIReduce.LogSquared.Coordinates.PeelWalk
public import GITheory.LogSquared.Classical.Reader

@[expose] public section

/-! # Check the accumulator against the prescribed perfect-cover section -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

namespace Peel
open scoped commutatorElement
open GI.LogSquared.Classical

open GI.FiniteAlgebra GI.LogSquared.Classical.Natural
variable {K G J V : Type} [Field K] [AddCommGroup V] [Module K V] [Group G] [Group J]
    (Q : ProjectiveRight K J V) (π : G →* J) [Fintype G] [DecidableEq G]
    [Group.IsPerfect G] (hs : Splits Q π) {s : List G} (hall : ∀ g, g ∈ s)

theorem exactReader : Words.Correct (raw Q π) (reader hs hall) := by
  obtain ⟨σ,hσ⟩ := id hs
  have hc := corrected Q π hσ
  have he : reader hs hall = (second Q π).comp σ := by
    ext g : 1
    exact entry_eq (t := reconstruct Q π s) (Words.lookup hc hall) g
  rw [he]
  exact hc

end Peel

end GI.LogSquared.Coordinates.Native
end
