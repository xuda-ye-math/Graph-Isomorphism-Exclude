module

public import GIReduce.LogSquared.Coordinates.ExactReader
public import GITheory.LogSquared.Classical.Dual
public import GITheory.LogSquared.Classical.FixedFamily

@[expose] public section

/-! # The reader for the dual is exactly the contragredient of the reader -/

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


open Module GI.LogSquared.Classical.Twist.Data

def contragredient (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    (V ≃ₗ[K] V) →* (Dual K V ≃ₗ[K] Dual K V) where
  toFun a := a.symm.dualMap
  map_one' := rfl
  map_mul' _ _ := rfl

theorem reader_dual (hd : Splits (dualAction Q) π) :
    reader hd hall = (contragredient K V).comp (reader hs hall) := by
  have hc : Words.Correct (raw (dualAction Q) π) ((contragredient K V).comp (reader hs hall)) := by
    intro g h
    exact (map_commutatorElement (contragredient K V) (raw Q π g) (raw Q π h)).symm.trans
      (congrArg (contragredient K V) (exactReader Q π hs hall g h))
  ext g : 1
  exact entry_eq (t := reconstruct (dualAction Q) π s) (Words.lookup hc hall) g

end Peel

end GI.LogSquared.Coordinates.Native
end
