module

public import GIReduce.Bound.LogSquared.VectorEntry.Install
public import GIReduce.Bound.LogSquared.VectorEntry.Price

@[expose] public section

/-!
# Closing all recursive vector addresses with the same dispatcher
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

variable {hd : 5 ≤ d} {a b m : ℕ}

abbrev extra (R : Frame j) (e : ℕ) := (vectors R e).sum (fullAttachments R e)

abbrev At (R : Frame j) (e : ℕ) (hd : 5 ≤ d) (c : Rules) (l t : ℕ) (x : (extra R e).Job) :=
  Stages.At R e hd (extra R e) c l t (.inr (.inr x))

abbrev Attached (R : Frame j) (e : ℕ) (hd : 5 ≤ d) (c : Rules) (l t work calls : ℕ) :=
  ∀ (x : FullAttachment R e) (go : At R e hd c l t (.inr x)), Wide.Action go work calls

def remaining (V : Service R e (Stages.jobs R e hd (extra R e)) c l t work calls)
    (U : Attached R e hd c l t work calls) :
    ∀ (x : (extra R e).Job) (go : At R e hd c l t x), Wide.Action go work calls
  | .inl y,go => by
    letI := y.isPrime
    letI := y.finite
    letI := y.dec
    exact V y.frame y.problem y.bounded y.sourced y.roots y.reached y.localMass _ go rfl rfl
      y.pair id (fun _ h => h)
  | .inr x,go => U x go

def close (main : GI.CFSG) (fee : ℕ) (hf : fee ≤ Cost.workFee j b)
    (select : Search R e (Cost.workFee j b))
    (stop : TerminalService R e c l t (Cost.workFee j b) (Cost.limit j m))
    (attach : Attached R e hd c l t (Cost.workFee j (Cost.coefficient e a b))
      (Cost.limit j (Cost.requests e m))) :
    Selected.Residual R e hd (extra R e) c l t a b m := by
  let inc : (extra R e).Inclusion (Stages.jobs R e hd (extra R e)) := Stages.remaining
  let V : Service R e (Stages.jobs R e hd (extra R e)) c l t
      (Cost.workFee j (Cost.coefficient e a b)) (Cost.limit j (Cost.requests e m)) :=
    bounded (a := a) main (((vectors R e).inl (fullAttachments R e)).trans inc)
    (((vectors R e).inr (fullAttachments R e)).trans inc) fee hf select stop
  exact install fee hf V (remaining V attach)

end GI.LogSquared.Wide.VectorEntry
end
