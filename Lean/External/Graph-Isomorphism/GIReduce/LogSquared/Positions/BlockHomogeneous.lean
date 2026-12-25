module

public import GIReduce.LogSquared.Positions.BlockAction

@[expose] public section

/-!
# The affine equality test is one line with last coordinate one
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module GI.FiniteAlgebra
variable {A Z V G k : Type} [Ring A] [Group G] [Field k]
    [AddCommGroup Z] [Module A Z] [Module k Z]
    [AddCommGroup V] [Module A V] [Module k V] {p : Z →ₗ[A] V}

namespace Lifts
variable (D : Lifts k G p)

variable [Algebra k A] [IsScalarTower k A Z]

def homogeneous (s : Split p) :=
  D.linear.homogenize (D.delta s) (D.delta_cocycle s)

omit [Algebra k A] [IsScalarTower k A Z] in
theorem translation (s t : Split p) (g : G) :
    D.delta s g = shift t s ↔ (D.send g s).lift = t.lift := by
  constructor
  · intro he
    apply LinearMap.ext
    intro v
    have hh : (D.send g s).lift v - s.lift v = t.lift v - s.lift v :=
      (congrArg (p.ker.subtype) (LinearMap.congr_fun he v))
    exact sub_left_inj.mp hh
  · intro he
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [delta, shift_apply, shift_apply, he]

theorem homogeneous_apply (s : Split p) (g : G) :
    (D.homogeneous s).act g (0,1) = (D.delta s g,1) := by
  rw [homogeneous, LinearRight.homogenize_one]
  change (D.linear.act g 0 + D.delta s g, (1 : k)) = _
  rw [map_zero, zero_add]

theorem line_iff (s t : Split p) (g : G) :
    (D.homogeneous s).subspaces.act (LinearRight.graphLine k 0) g =
      LinearRight.graphLine k (shift t s) ↔ (D.send g s).lift = t.lift := by
  rw [homogeneous, LinearRight.homogenize_iff, ← D.translation]
  change D.linear.act g 0 + _ = _ ↔ _
  rw [map_zero, zero_add]

end Lifts

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

