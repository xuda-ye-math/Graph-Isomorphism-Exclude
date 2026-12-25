module

public import GIReduce.Bound.LogSquared.VectorEntry.Split
public import Isomorphism.LogSquared.GuardRAM.Order

@[expose] public section

/-! # Eliminating the provisional guards on actual attachments -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track
universe i
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

variable (main : GI.CFSG) (inc : (vectors R e).Inclusion X)
    (aux : (fullAttachments R e).Inclusion X)

variable (A : Relative N u w v)
    (hn : N.Bounds (size j e)) (src : GI.Vector.Source.Sourced N.action (size j e))
    (hr : A.roots.length ≤ (size j e)^12) (path : Track.Reaches R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (z : (Track.family R e X).Node) (go : Track.Respond R e X c l t z)
    (hl : (Track.family R e X).label z = A.profile.label)
    (hm : (Track.family R e X).mass z = A.profile.mass)
    (y : N.VectorPair) (finish : N.Raw → (Track.family R e X).Reply z)
    (sound : ∀ a, y.Good a → (Track.family R e X).Good z (finish a))
    {H : X.Job → Prop} {f : Inputs R c l t}

set_option maxHeartbeats 850000 in
theorem safe_split (fee : ℕ) (T : Split.Branch A.linear A.top.ker)
    (ok : Permits H inc aux) (hp : N.points.Nodup) (hf : Honest go f) :
    Safe X H z ((split main inc aux fee N A hn src hr path localMass z go hl hm y finish sound T).visits f) := by
  dsimp only [split]
  apply Ordered.safe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf
  · exact safe_probe main inc A _ hn src path localMass z go hl _ _ ok hp f
  · intro i k
    exact safe_cell main inc A _ hn src path localMass z go hl _ ok hp f y i k
  intro r g rows h seen probe q hq
  rw [List.mem_singleton] at hq
  subst q
  refine ok.attach _ hp ?_
  exact FullAttachment.reached_gate _ fee g rows seen probe

end GI.LogSquared.Wide.VectorEntry
end
