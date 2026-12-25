module

public import GIReduce.Bound.LogSquared.Stages.History
public import Isomorphism.LogSquared.GuardRAM.Stamped

@[expose] public section

/-! # The proof-only fallback issues no recursive child -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Stages
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}}
open GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype

variable (v : Principal.Packet R e hd)
open GI.Abelian.Preliminary GI.Vector.Affine.Frame.Types GI.Abelian.Types
variable (b₀ : Tables.Answer (v.item.task.Γ v.frame))
    (a₀ : v.item.task.PrincipalRequest v.frame v.item.inside v.live)
    (ha : v.item.task.LinearFits v.frame v.item.inside v.live a₀)
    (h : Track.Reaches R e (v.item.task.preliminaryState v.frame v.item.inside v.live))
    (go : Route v X c w u (.preliminary b₀ a₀ ha) h)



variable (main : GI.CFSG) (r : Reserve R e c u) (a fee : ℕ)
    (budget : Track.returnCost j e a + fee + fee ≤ work) (one : 1 ≤ calls)
    (start : ProbeValid v b₀ → linearStart v b₀ a₀ ha h go work calls)

set_option maxHeartbeats 760000 in
theorem only_history (f : Inputs R c w u) :
    Only (jobs R e hd X) (.inr (.inr (.inl (replace v (.preliminary b₀ a₀ ha) h))))
      ((history v b₀ a₀ ha h go main r a fee budget one start).visits f) := by
  unfold history
  split
  · rename_i hb
    exact only_stamped v b₀ a₀ ha h go main r a fee budget one hb (start hb) f
  intro y hy
  obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hy
  exact False.elim (List.not_mem_nil ht)

end GI.LogSquared.Wide.Stages
end
