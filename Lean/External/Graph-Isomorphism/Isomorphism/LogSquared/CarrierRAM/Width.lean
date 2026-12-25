module

public import Isomorphism.LogSquared.CarrierRAM.Charts
public import GIReduce.Bound.LogSquared.Synchronized.Reach

@[expose] public section

/-! # Chart widths from the compact frame and the reached marked cover -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.Carrier
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open Track
variable {d e : ℕ} {j : Internal d} {R : Frame j}

open GI.Quartic.Large.Linear GI.Quartic.OrdinaryRAM
open Jobs.Visible.Limits
open GI.RAM GI.RAM.Formula

open GI.Faithful.Ordinary.Elementary GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open scoped IsMulCommutative GI.Faithful.Layer.Slice
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype
variable {hd : 5 ≤ d}

theorem degree_le (main : GI.CFSG) (v : Active.Packet R e hd) :
    Active.degree v.item v.seed v.mark + 2 ≤ Cost.extent j e := by
  have h := (by decide : 2 ≤ 16).trans j.min_measure
  exact ((Track.full_degree main v.path).trans (Track.Child.power_bound e d j.measure h)).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega))
      (by unfold Track.Child.sizePower; omega))

theorem cap_large (j : Internal d) (e : ℕ) :
    Cost.extent j e ≤ (Cost.extent j e)^chartPower :=
  Nat.le_self_pow (by decide : chartPower ≠ 0) _

theorem linear_width (v : Wide.Principal.Packet R e hd) :
    (v.item.task.linearCounts v.frame v.item.inside v.live).width ≤
      (Cost.extent j e)^chartPower := by
  apply (v.item.task.linear_count_bound v.frame v.item.inside v.live).trans
  rw [Available.extent,Monomial.eval,pow_zero,one_mul,chartPower,Nat.mul_assoc,
    Nat.pow_mul (Cost.extent j e) 10]
  exact Nat.pow_le_pow_left v.extent _

set_option maxHeartbeats 790000 in
theorem marked_width (main : GI.CFSG) (v : Active.Packet R e hd) :
    (markedCounts v).width ≤ (Cost.extent j e)^chartPower := by
  let n := (v.job.single hd).measure
  let q := v.item.task
  have h₀ : 16 ≤ n := q.leaf.size.large
  have h : n^12 ≤ (Cost.extent j e)^chartPower := by
    rw [chartPower,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left ((v.job.single_size hd).trans (Nat.pow_le_pow_left v.extent 13)) _
  have self := Nat.le_self_pow (by decide : 12 ≠ 0) n
  have six := Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le h₀) (by decide : 6 ≤ 12)
  have ht : v.frame.degree ≤ n := by
    have hm := (v.job.single hd).degree_le
    change v.job.degree + 1 + 2 ≤ n at hm
    exact v.frame.degree_le.trans (by omega)
  have hr := (v.seed.orbit_count (q.gamma v.frame) q.leaf.simple v.nonprincipal).trans
    q.leaf.size.dimension
  have hc := (Nat.le_add_right _ 2).trans ((degree_le main v).trans (cap_large j e))
  exact max_le (h₀.trans (self.trans h)) (max_le (q.leaf.size.degree.trans (six.trans h))
    (max_le (ht.trans (self.trans h)) (max_le (hr.trans (six.trans h))
      (max_le (q.leaf.size.gens.trans h) (max_le ((q.gamma_length v.frame).trans h) hc)))))

end GI.LogSquared.Wide.VectorEntry.Carrier
end
