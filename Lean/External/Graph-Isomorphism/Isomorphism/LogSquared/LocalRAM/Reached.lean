module

public import Isomorphism.LogSquared.LocalRAM.Legs

@[expose] public section

/-!
# Every child of a requested leg occurs in the root traversal

The induction hypothesis will only be needed for calls actually
on the path. The inclusion is obtained from the selected leg's
own list of visits, even when it occurs more than once.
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

theorem leg_reached (hz : Used N h P f e (.inl z)) (q : Leg z)
    (hq : q ∈ asked N h P f e z) :
    ∀ t ∈ (legs N h z q).visits (x.supply P f e),
      Used N h P f e ((networkTree N h).B.next (.inl z) t) := by
  refine Local.reachedBelow (asked N h P f e z)
    (fun r => (legs N h z r).visits (x.supply P f e))
    (fun t => Used N h P f e ((networkTree N h).B.next (.inl z) t)) ?_ q hq
  exact fun t ht => Reach.next hz t ht

def transcript (s : Leg z → Script) : Script := (asked N h P f e z).flatMap s

def value := z.job.encodeReply ((z.frame.rawLayers z.exact x.hd (N.fee z)).run
  (supplied N h P f e z))

variable (spec : ∀ z : x.OrdinaryAt l, Leg z → Script → Prop)

def localRule : Stack.Rule := fun input log answer =>
  ∃ (z : x.OrdinaryAt l) (s : Leg z → Script),
    Used N h P f e (.inl z) ∧
    (∀ q ∈ asked N h P f e z, spec z q (s q)) ∧
    input = Codec.nat.put x.j.measure ++ visiblePacket z.frame ∧
    log = transcript N h P f e z s ∧ answer = value N h P f e z

def Realized : Prop :=
  ∀ z : x.OrdinaryAt l, Used N h P f e (.inl z) →
    ∀ q ∈ asked N h P f e z, ∃ s, Certifies N h E P f e z q s ∧ spec z q s

theorem ordinary_of_legs (ok : Realized N h E P f e spec) :
    OrdinaryScripts N h E P f e (localRule N h P f e spec) := by
  intro t ht
  obtain ⟨s,hs⟩ := Local.pickScripts _ _ (ok t ht)
  obtain ⟨log,out⟩ := recorded_legs N h E P f e t (s := s) (fun q hq => (hs q hq).1)
  exact ⟨_,log,t,s,ht,fun q hq => (hs q hq).2,rfl,rfl,out⟩

end Job

end GI.LogSquared.Wide.Wire
end
