module

public import GIReduce.Bound.LogSquared.Stages.History
public import GIReduce.Bound.LogSquared.Stages.Orbit

@[expose] public section

/-!
# Dispatch across the two preliminary packet types and vector calls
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

variable (main : GI.CFSG) (r : Reserve R e c u) (a fee : ℕ)
    (budget : Track.returnCost j e a + fee + fee ≤ work) (one : 1 ≤ calls)
    {W N : ℕ} (localWork : fee + (0 + 3*work) ≤ W) (short : 3*calls ≤ N)
    (mark : ∀ (v : Active.Packet R e hd) (go : At R e hd X c w u (.inl v)),
      markedStart v go work calls)
    (panel : ∀ (v : Principal.Packet R e hd) b₀ a₀ ha h
      (go : Route v X c w u (.preliminary b₀ a₀ ha) h),
      ProbeValid v b₀ → linearStart v b₀ a₀ ha h go work calls)
    (compare : ∀ (v : Principal.Packet R e hd) z x y h
      (go : Route v X c w u (.compare z x y) h), Wide.Action go W N)
    (probe : ∀ (v : Principal.Packet R e hd) z h
      (go : Route v X c w u (.probe z) h), Wide.Action go W N)
    (rest : ∀ (v : X.Job) (go : At R e hd X c w u (.inr (.inr v))), Wide.Action go W N)

set_option maxHeartbeats 1000000 in
def extra (z : (jobs R e hd X).Job) (go : At R e hd X c w u z) : Wide.Action go W N := by
  rcases z with v | v | v
  · exact (markedAction v go fee (orbit v go main r a fee budget one
      (mark v go))).widen go localWork short
  · suffices dispatch : ∀ t h (g : Route v X c w u t h), Wide.Action g W N from
      dispatch v.question v.path go
    intro t h g
    cases t with
    | compare z x y => exact compare v z x y h g
    | probe z => exact probe v z h g
    | preliminary b₀ a₀ ha =>
      exact (linearAction v b₀ a₀ ha h g fee
        (history v b₀ a₀ ha h g main r a fee budget one
          (panel v b₀ a₀ ha h g))).widen g localWork short
  · exact rest v go

end GI.LogSquared.Wide.Stages
end
