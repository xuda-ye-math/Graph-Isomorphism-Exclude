module

public import GIReduce.LogSquared.Positions.TreeDualImageCalls
public import GIReduce.LogSquared.Positions.TreePassiveRoundProject

@[expose] public section

/-!
# Inflate the actual subgroup by a fibre product, preserving the entire answer
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service Function
variable {p d : ℕ} [Fact p.Prime] {α H L X Y : Type} [Group H] [Group L]
    [Fintype X] [DecidableEq X] [DecidableEq H]
    (D : Domain H X) (η : L →* H) (he : Surjective η) (j : Cyclic (ZMod p) H d α)

omit [DecidableEq H] in
theorem forward_injective : Injective (forward j.incl η) := by
  intro a b h
  refine Subtype.ext (Prod.ext (j.injective ?_) h)
  change j.incl (back j.incl η a) = j.incl (back j.incl η b)
  rw [bridge_agree,bridge_agree,h]

omit [DecidableEq H] in
theorem forward_range :
    (forward j.incl η).range = j.incl.range.comap η := by
  ext y
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨back j.incl η a, bridge_agree _ _ a⟩
  · rintro ⟨a,ha⟩
    exact ⟨⟨(a,y),ha⟩,rfl⟩

include he in
def inflateJob (s : Seeds (bridge j.incl η)) : Cyclic (ZMod p) L d α := by
  let _ : DecidableEq j.H := j.injective.decidableEq
  exact {
    H := bridge j.incl η
    incl := forward j.incl η
    injective := forward_injective η j
    seeds := s
    F := j.F
    V := j.V
    C := j.C
    task := j.task.pullback (back j.incl η)
    x := j.x
    y := j.y
    size := j.size
    restore := fun a => j.restore (projectBridge j.incl η (endpointDomain j D) he a) }

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

