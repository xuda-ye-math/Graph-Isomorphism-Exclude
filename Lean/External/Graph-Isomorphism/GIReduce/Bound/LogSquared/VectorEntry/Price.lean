module

public import GIReduce.Bound.LogSquared.VectorEntry.Split

@[expose] public section

/-!
# The partition and both local fees fit the existing rate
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

variable {a b m : ℕ}
open LogSquaredBudget (sum power)

theorem partition_cost (j : Internal d) (e a b : ℕ) :
    Cost.workFee j b + (size j e)^96 + Cost.workFee j b ≤
      Cost.workFee j (Cost.coefficient e a b) := by
  have h := power (power (power (Cost.extent_paid j e) 10) 39) 96
  have hb := le_refl (LogSquaredBudget b b j.measure d)
  refine (sum (sum hb h) hb).trans (Cost.embed ?_ ?_)
  all_goals
    have hp := Nat.mul_le_mul_left (Track.Child.sizePower e + 1 + 1)
      (show 78 ≤ Stair.price a from Nat.le_add_right _ _)
    unfold Cost.coefficient Cost.rate
    omega

theorem packet_count (j : Internal d) (e m : ℕ) :
    Cost.limit j m ≤ Cost.limit j (Cost.requests e m) := by
  have h := j.min_measure
  exact Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega))
    (by unfold Cost.requests; omega)

def bounded (main : GI.CFSG) (inc : (vectors R e).Inclusion X)
    (aux : (fullAttachments R e).Inclusion X)
    (fee : ℕ) (hf : fee ≤ Cost.workFee j b)
    (select : Search R e (Cost.workFee j b))
    (stop : TerminalService R e c l t (Cost.workFee j b) (Cost.limit j m)) :
    Service R e X c l t (Cost.workFee j (Cost.coefficient e a b))
      (Cost.limit j (Cost.requests e m)) :=
  fun N A hn src hr path localMass z go hl hm y finish sound =>
    (dispatch _ select stop
      (fun M F hm src' hs reach bound x step h₁ h₂ pair ret valid branch =>
        (split main inc aux fee M F hm src' hs reach bound x step h₁ h₂ pair ret valid branch).widen
          step hf (Nat.zero_le _))
      N A hn src hr path localMass z go hl hm y finish sound).widen go
        (partition_cost j e a b) (packet_count j e m)

end GI.LogSquared.Wide.VectorEntry
end
