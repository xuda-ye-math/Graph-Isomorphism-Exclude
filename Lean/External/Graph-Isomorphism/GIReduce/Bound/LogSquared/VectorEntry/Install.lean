module

public import GIReduce.Bound.LogSquared.VectorEntry.Entries
public import GIReduce.Bound.LogSquared.Selected.Install

@[expose] public section

/-!
# Reducing both unresolved principal actions to homogeneous transport
-/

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

open GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype
variable {hd : 5 ≤ d} (L : Principal.Packet R e hd)
variable {a b m : ℕ} (fee : ℕ) (hf : fee ≤ Cost.workFee j b)

include hf in
theorem enlarge : fee ≤ Cost.workFee j (Cost.coefficient e a b) := by
  have hb : b ≤ Cost.rate e a b := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hc := hb.trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 15*640+2))
  exact hf.trans (Cost.embed hc hc)

def install (V : Service R e (Stages.jobs R e hd X) c l t
      (Cost.workFee j (Cost.coefficient e a b)) (Cost.limit j (Cost.requests e m)))
    (rest : ∀ (x : X.Job) (go : Stages.At R e hd X c l t (.inr (.inr x))),
      Wide.Action go (Cost.workFee j (Cost.coefficient e a b)) (Cost.limit j (Cost.requests e m))) :
    Selected.Residual R e hd X c l t a b m where
  compare v := comparison v fee (enlarge fee hf) V
  probe v := probe v fee (enlarge fee hf) V
  rest := rest

end GI.LogSquared.Wide.VectorEntry
end
