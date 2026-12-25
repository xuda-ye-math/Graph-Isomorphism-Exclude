module

public import Isomorphism.LogSquared.LocalRAM.Dispatch
public import Isomorphism.LogSquared.LocalRAM.Pieces
public import Isomorphism.LogSquared.LocalRAM.Occurrence

@[expose] public section

/-!
# The actual leg dispatcher of an ordinary mixed node

The network determines the continuation, ticket and price. Both
the child visits and the external requests below use this one
continuation, with the same answers as the second pass.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace Job

variable {p r : ℕ} {P : Projections c w} {f : Responses}
    {y : α → Job}


open GI.Quartic.OrdinaryRAM (visiblePacket initialVisible AuxWire Reach)
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame
universe i

variable {u l a b m : ℕ} {x : Job} {main : GI.CFSG}

variable (N : Net.{i} x main c w u l a b m)
    (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)


variable (z : x.OrdinaryAt l)
abbrev Leg (z : x.OrdinaryAt l) := z.frame.RawRemaining z.exact x.hd

def legs :=
  let T := networkTree N h
  (N.regular z (T.program.recall (.inl z))).choose N.reserve N.enough (N.fee z) a

def asked := Pieces.asked (N.fee z) (legs N h z) (x.supply P f e)

def supplied := Pieces.supplied (legs N h z) (x.supply P f e)

def Certifies (q : Leg z) (s : Script) : Prop :=
  Local.Reports (encoding N h E).wire (networkTree N h).program
    (x.supply P f e) (legs N h z q) s

set_option maxHeartbeats 950000 in
theorem recorded_legs {s : Leg z → Script}
    (ok : ∀ q ∈ asked N h P f e z, Certifies N h E P f e z q (s q)) :
    Recorded N h E P f e (.inl z) ((asked N h P f e z).flatMap s) ∧
    answerAt N h E P f e (.inl z) =
      z.job.encodeReply ((z.frame.rawLayers z.exact x.hd (N.fee z)).run
        (supplied N h P f e z)) :=
  Local.structural (B := (networkTree N h).B) (W := (encoding N h E).wire) (P := (networkTree N h).program)
    (x := .inl z) (f := x.supply P f e) (N.fee z) (legs N h z) (s := s)
    ok rfl rfl rfl

theorem leg_good (hf : ∀ d h (v : Faithful.Input d), v.Good (f d h v))
    (q : Leg z) (hq : q ∈ asked N h P f e z) :
    q.Good (supplied N h P f e z q) :=
  (legs N h z q).valid _ (Pieces.inside (N.fee z) (legs N h z) _ q hq)
    (fun y _ => supply_good hf y) (fun _ _ _ => network_good N h P e hf _)
end Job

end GI.LogSquared.Wide.Wire
end
