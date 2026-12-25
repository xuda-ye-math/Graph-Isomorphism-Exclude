module

public import GIReduce.LogSquared.Positions.TreePassiveRoundVisit

@[expose] public section

/-!
# All residual events in a frame carry the original multiplier and width bound
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree GI.LogSquared.Models
variable {p ℓ t W j a b k q : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

variable (K : PanelKit p) (ht : 0 < t)
    (go : RoundSolver (panelEncoding p ℓ) (pairRate 1) t W (j+1))
    (E : Envelope Y) [Group.IsSolvable E.image]
    (v : Instance p Y z) (h : E.Allows v) (hp : 0 < v.d)
    (S : PanelState p ℓ v.P) (r : InRound t (pairRate 1) W j v.P)

local notation "input" => roundInputs K.main ht go E (K.engine ℓ)

def Reached (K : PanelKit p) (ℓ t W j a b : ℕ) (w : Instance p Y z)
    (g : Task (named w.P.L w.q.incl) (perm w.q.incl) z.t) :=
  Visit K ℓ t W j a w g ∧ w.P.widthSum ≤ b

theorem frame_support (s : 0 < v.d → PanelState p ℓ v.P)
    (radius : ∀ hp, (s hp).radius = a) (hw : v.P.widthSum ≤ b) :
    ∀ e ∈ (frameRun K.main input v h (fun d => ⟨s d,⟨r⟩⟩)).log.events,
      e.validGap (Reached K ℓ t W j a b) := by
  apply frame_valid K.main input _ (fun w d => d.1.radius = a ∧ w.P.widthSum ≤ b)
  · intro w hv hd d hd' g large he
    have hs : Group.IsSolvable (perm w.q.incl).toPerm.range :=
      Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hv.2.2)
    exact ⟨⟨hd,large,he,hs,d.2.down,d.1.prime,d.1.axes,d.1.window,
      hd'.1 ▸ d.1.fits,d.1.cutoff⟩,hd'.2⟩
  · intro w hv hd d hd' i _ _ _
    exact ⟨hd'.1,(width_without w.P i.1).trans hd'.2⟩
  · exact fun hp => ⟨radius hp,hw⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

