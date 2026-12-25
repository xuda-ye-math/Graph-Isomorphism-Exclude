module

public import GIReduce.LogSquared.Coordinates.Extra

@[expose] public section

/-!
# Scalar motion preserves the added labels
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
variable {G : Type} [Group G] {ρ : LinearRight E G V} {D : Decomposition ρ}

namespace Refinement
variable [DecidableEq E] (R : Refinement D)

theorem send_scalar (l : R.Labels) (g : G) (x : D.X) (hf : D.motion.π g x = x)
    (c : E) (hc : ∀ v, D.motion.move g v x = c • v x) :
    R.send l g x = l x := by
  apply unique_choice
  intro t ht
  let v : ∀ i, D.V i := Function.update (fun _ => 0) x t
  have hv : v x = t := Function.update_self ..
  have he := (R.zero l g x v).mp (by
    change (R.extra x).q (R.send l g x) (D.motion.move g v x) = 0
    rw [hc,hv,map_smul,ht,smul_zero])
  rw [hf,hv] at he
  exact he

theorem send_empty (l : R.Labels) (g : G) (x : D.X) (he : R.tables x = none) :
    R.send l g x = l x := by
  have hs : Subsingleton (R.extra x).I := by
    unfold extra
    rw [he]
    exact inferInstanceAs (Subsingleton Unit)
  exact hs.elim _ _

end Refinement
end

end GI.LogSquared.Coordinates

