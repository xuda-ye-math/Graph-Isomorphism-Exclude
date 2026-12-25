module

public import GIReduce.Bound.LogSquared.Principal.Controller
public import GIReduce.Bound.LogSquared.Principal.Packet

@[expose] public section

/-!
# Discharging the principal branch with the same root prices
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Principal
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
variable (ha : ¬ q.task.topOnly F)
    (hi : q.Inside (F.partSlice (some false)) F.leftover) (main : GI.CFSG)

variable (ht : F.Exact) (hs : Mixed.Source y.frame F)
open GI.FiniteAlgebra.Transport
open Focused Equations
variable (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ Cost.workFee j b) (hr : tablePower e ≤ w)
    (inc : (packets R e hd).Inclusion X)
    (go : Respond R e X (Early.rules e w A C) w u (Sum.inl y))

theorem less (n a b f v : ℕ) : v ≤ a + total n b v f := by
  unfold total
  omega

def install {t : ℕ} : Active.Linear y go hd k (Cost.workFee j (topWork r w b m))
    (Cost.limit j (topCalls r w t)) := by
  intro g F hs ht hg q hi ha edges _ x hx _ _
  let D := controller go q ha main ht hs (ports q ha hi ht hs hg edges inc)
    (Early.ready R A C hw hu) (Hierarchy.atOrigin fee main he r hd hf) (room hg hr) x hx
  apply (D.charge fee).price
  · exact (Nat.add_le_add_left (less _ _ _ _ _) _).trans (work_bound (F := F) fee r hf hr hg)
  · exact (Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (calls_bound r hr t))


end GI.LogSquared.Wide.Principal
end
