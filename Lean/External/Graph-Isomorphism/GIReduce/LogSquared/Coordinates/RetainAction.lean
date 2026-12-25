module

public import GIReduce.LogSquared.Coordinates.RetainEquiv
public import GIReduce.LogSquared.Coordinates.CopyAction

@[expose] public section

/-!
# Stationary comparisons descend through the extra label field
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
namespace Refinement
variable {G : Type} [Group G] {ρ : LinearRight E G V} {D : Decomposition ρ}
    [DecidableEq E] (R : Refinement D) (S : D.Scheme)
    (hd : 0 < finrank E V) (a : Pieces.Label (R.scheme S hd).pieces) (x : D.X) (hx : R.tables x = none)


variable {H : Type} [Group H] (T : Normalized E H (S.Slot (R.prior S hd a) x))
    (g : (R.scheme S hd).labels.stabilizer a) (t : H)

theorem keep_factor (hx : R.tables x = none)
    (ht : ∃ c : Eˣ, ∀ w, (S.pieces x).q (R.prior S hd a x) (D.motion.move g.val w x) =
      (c : E) • T.act t ((S.pieces x).q (R.prior S hd a x) (w x))) :
    ∃ c : Eˣ, ∀ v, ((R.scheme S hd).fixed a).move g v x =
      (c : E) • (T.reframe (R.keep S hd a x hx)).act t (v x) := by
  obtain ⟨c,hc⟩ := ht
  refine ⟨c,fun v => (R.keep S hd a x hx).injective ?_⟩
  choose w hw using fun j => ((R.scheme S hd).pieces j).onto (a j) (v j)
  rw [map_smul,Normalized.reframe_apply]
  unfold TensorMotion.move
  erw [← hw,← hw x,(R.scheme S hd).fixed_slot a g x (w _),keep_apply,keep_apply]
  exact hc w

end Refinement
end

end GI.LogSquared.Coordinates

