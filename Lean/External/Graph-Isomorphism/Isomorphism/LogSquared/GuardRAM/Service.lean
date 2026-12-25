module

public import GIReduce.Bound.LogSquared.VectorEntry.Price
public import Isomorphism.LogSquared.GuardRAM.Split

@[expose] public section

/-! # The priced partition dispatch preserves reachable side conditions -/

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

variable {a b m : ℕ}
open LogSquaredBudget (sum power)

def SafeService (H : X.Job → Prop) (V : Service R e X c l t work calls) : Prop :=
  ∀ {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)
    hn src hr path localMass z go hl hm y finish sound f,
    N.points.Nodup → Honest go f →
    Safe X H z ((V N A hn src hr path localMass z go hl hm y finish sound).visits f)

variable {H : X.Job → Prop} {inc : (vectors R e).Inclusion X}
    {aux : (fullAttachments R e).Inclusion X}

theorem safe_bounded (main : GI.CFSG) (ok : Permits H inc aux)
    (fee : ℕ) (hf : fee ≤ Cost.workFee j b)
    (select : Search R e (Cost.workFee j b))
    (stop : TerminalService R e c l t (Cost.workFee j b) (Cost.limit j m)) :
    SafeService H (bounded (a := a) main inc aux fee hf select stop) := by
  intro p u w v h P iI hP N A hn src hr path localMass z go hl hm y finish sound f hp honest
  dsimp only [bounded,dispatch,Action.widen,Stages.charge]
  split
  · exact safe_nil H
  exact safe_split main inc aux A hn src hr path localMass z go hl hm y finish sound fee _ ok hp honest

variable (z : (Track.family R e X).Node) (go : Track.Respond R e X c l t z)
    (fee : ℕ) (hf : fee ≤ work)
theorem safe_solve (V : Service R e X c l t work calls) (N : GI.Vector.Affine.Frame.{0,0} p P d)
    (A : Relative N u w v) (hn : N.Bounds (size j e))
    (src : GI.Vector.Source.Sourced N.action (size j e)) (hr : A.roots.length ≤ (size j e)^12) (path : Track.Reaches R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (hl : (Track.family R e X).label z = A.profile.label)
    (hm : (Track.family R e X).mass z = A.profile.mass)
    (x y : N.V) (finish : N.Raw → (Track.family R e X).Reply z)
    (sound : ∀ a, answers a = A.denote ⁻¹' {g | A.linear.act g x = y} →
      Tables.Compact (Fintype.card P) a → (Track.family R e X).Good z (finish a))
    (safe : SafeService H V) (hp : N.points.Nodup) {f : Inputs R c l t}
    (honest : Honest go f) :
    Safe X H z ((solve z go fee hf V N A hn src hr path localMass hl hm x y finish sound).visits f) := by
  dsimp only [solve]
  split
  · exact safe_nil H
  exact safe N A hn src hr path localMass z go hl hm _ finish _ f hp honest

end GI.LogSquared.Wide.VectorEntry
end
