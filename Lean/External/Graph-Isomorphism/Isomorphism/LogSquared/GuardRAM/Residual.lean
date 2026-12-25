module

public import GIReduce.Bound.LogSquared.VectorEntry.Recursive
public import Isomorphism.LogSquared.GuardRAM.Admissible

@[expose] public section

/-! # Recursive vector solutions preserve the job invariant -/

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

variable {hd : 5 ≤ d} {a b m : ℕ}

open GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype

structure Kept (S : Selected.Residual R e hd (extra R e) c l t a b m) : Prop where
  compare : ∀ (v : Principal.Packet R e hd) z x y h g, v.item.task.Ordered → closed (S.compare v z x y h g)
  probe : ∀ (v : Principal.Packet R e hd) z h g, v.item.task.Ordered → closed (S.probe v z h g)
  rest : ∀ v g, eligible R e hd (.inr (.inr v)) → closed (S.rest v g)


theorem kept_close (main : GI.CFSG) (fee : ℕ) (hf : fee ≤ Cost.workFee j b)
    (select : Search R e (Cost.workFee j b))
    (stop : TerminalService R e c l t (Cost.workFee j b) (Cost.limit j m))
    (attach : Attached R e hd c l t (Cost.workFee j (Cost.coefficient e a b))
      (Cost.limit j (Cost.requests e m))) (clean : Clean attach) :
    Kept (close main fee hf select stop attach) := by
  have svc : SafeService (eligible R e hd) _ := safe_bounded (a := a) main (permits (hd := hd)) fee hf select stop
  constructor
  · intro v z x y h g ho f honest
    exact safe_comparison v fee (enlarge fee hf) _ z x y h g ho svc honest
  · intro v z h g ho f honest
    exact safe_kernel v fee (enlarge fee hf) _ z h g ho svc honest
  · rintro (v|v) g ok f honest
    · change Child R e at v
      exact svc v.frame v.problem v.bounded v.sourced v.roots v.reached v.localMass _ g rfl rfl
        v.pair id (fun _ h => h) f ok honest
    · exact safe_only _ (clean v g f)

end GI.LogSquared.Wide.VectorEntry
end
