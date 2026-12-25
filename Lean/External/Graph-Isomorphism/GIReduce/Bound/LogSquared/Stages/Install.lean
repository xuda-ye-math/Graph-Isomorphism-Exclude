module

public import GIReduce.Bound.LogSquared.Stages.Budget

@[expose] public section

/-!
# Auxiliary actions at the same rates as the ordinary network
-/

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
attribute [local instance] Task.finiteImage

attribute [local instance] Task.typeDecidable Task.typeFintype
open Cost

structure Services (R : Frame j) (e : ℕ) (hd : 5 ≤ d) (X : Tariff.Auxiliary.{i})
    (c : Rules) (w u a b m : ℕ) where
  mark : ∀ (v : Active.Packet R e hd) (go : At R e hd X c w u (.inl v)),
    markedStart v go (workFee j b) (limit j m)
  panel : ∀ (v : Principal.Packet R e hd) b₀ a₀ ha h
    (go : Route v X c w u (.preliminary b₀ a₀ ha) h),
    ProbeValid v b₀ → linearStart v b₀ a₀ ha h go (workFee j b) (limit j m)
  compare : ∀ (v : Principal.Packet R e hd) z x y h
    (go : Route v X c w u (.compare z x y) h),
    Wide.Action go (workFee j (coefficient e a b)) (limit j (Cost.requests e m))
  probe : ∀ (v : Principal.Packet R e hd) z h (go : Route v X c w u (.probe z) h),
    Wide.Action go (workFee j (coefficient e a b)) (limit j (Cost.requests e m))
  rest : ∀ (v : X.Job) (go : At R e hd X c w u (.inr (.inr v))),
    Wide.Action go (workFee j (coefficient e a b)) (limit j (Cost.requests e m))

def install (main : GI.CFSG) (r : Reserve R e c u) (fee : ℕ) (hf : fee ≤ workFee j b)
    (S : Services R e hd X c w u a b m)
    (z : (jobs R e hd X).Job) (go : At R e hd X c w u z) :
    Wide.Action go (workFee j (coefficient e a b)) (limit j (Cost.requests e m)) :=
  extra main r a fee (ordinaryRoom hf) (oneCall (m := m)) (workRoom hf) callsRoom
    (fun v g hs => (S.mark v g hs).price matchingRoom le_rfl)
    (fun v b₀ a₀ ha h g hb hs => (S.panel v b₀ a₀ ha h g hb hs).price matchingRoom le_rfl)
    S.compare S.probe S.rest z go

end GI.LogSquared.Wide.Stages
end
