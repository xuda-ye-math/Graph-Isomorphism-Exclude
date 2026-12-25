module

public import Isomorphism.First.Quartic.Ordinary.Residual.Handler
public import Isomorphism.First.Alternative.Promotion.Wire
public import Isomorphism.First.Alternative.Short.Second.Visible
public import Isomorphism.First.Alternative.Short.Compress.Reply
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Branch

@[expose] public section

/-!
# The two physical sorts of mixed node

An ordinary ticket carries the fixed measure of its original root
and the visible presentation of its own frame. The other summand
has an encoding supplied by the auxiliary job family. Only a short
question is visible to the caller's external dialogue.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe u

structure AuxWire (X : Tariff.Auxiliary.{u}) where
  input : X.Job → Bits
  output : ∀ z, X.Reply z → Bits

variable {d : ℕ} {j : Internal d} {X : Tariff.Auxiliary.{u}}

def packet (R : Frame j) :=
  FrameTable.Promotion.wrap (FrameTable.Promotion.key R.owner)
    (FrameTable.installedVector R) j.payload.encode

def regular (R : Frame j) {e : ℕ} (y : Mixed.Ticket R e) :=
  Codec.nat.put j.measure ++ packet y.frame

def AuxWire.wire (A : AuxWire X) (R : Frame j) (e : ℕ) (c : Rules) :
    Wire (Mixed.family R e X) (fun z : R.Request c => z.val.Reply) where
  input
    | .inl y => false :: regular R y
    | .inr z => true :: A.input z
  output
    | .inl y => y.job.encodeReply
    | .inr z => A.output z
  question z := ShortRead.Second.question j.measure z.val
  answer z := z.val.wireReply

def initial (R : Frame j) :=
  false :: (Codec.nat.put j.measure ++ packet R)

theorem root_input (A : AuxWire X) (R : Frame j) (e : ℕ) (c : Rules)
    (he : R.Exact) (hm : 0 < R.taskMass) :
    (A.wire R e c).input (.inl (Mixed.Ticket.initial R he hm)) = initial R := rfl

end GI.Quartic.OrdinaryRAM
