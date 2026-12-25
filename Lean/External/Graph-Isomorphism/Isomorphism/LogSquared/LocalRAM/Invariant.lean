module

public import Isomorphism.LogSquared.LocalRAM.Screen
public import Isomorphism.LogSquared.LocalRAM.Reached

@[expose] public section

/-!
# Pointwise lifts along reached paths

A numerical ticket does not specify the lift on every slot. Track it
by induction over the chronological children of each requested leg.
The auxiliary invariant may carry additional information.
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

def Frames : Prop :=
  ∀ t : x.OrdinaryAt l, Used N h P f e (.inl t) → FrameTable.Pointwise t.frame

variable (extra : N.X.Job → Prop)

def anchor : Node N h → Prop :=
  Sum.elim (fun t : x.OrdinaryAt l => FrameTable.Pointwise t.frame) extra

def AlongLegs : Prop :=
  ∀ t : x.OrdinaryAt l, Used N h P f e (.inl t) → FrameTable.Pointwise t.frame →
    ∀ q ∈ asked N h P f e t, ∀ r ∈ (legs N h t q).visits (x.supply P f e),
      anchor N h extra ((networkTree N h).B.next (.inl t) r)

def AlongExtra : Prop :=
  ∀ t : N.X.Job, Used N h P f e (.inr t) → extra t →
    ∀ r ∈ (networkTree N h).program.trace (.inr t) (x.supply P f e),
      anchor N h extra ((networkTree N h).B.next (.inr t) r)

theorem frames_of_steps (ord : AlongLegs N h P f e extra)
    (aux : AlongExtra N h P f e extra) : Frames N h P f e := by
  suffices ∀ t : Node N h, Used N h P f e t → anchor N h extra t from
    fun t ht => this (.inl t) ht
  intro t ht
  induction ht with
  | root => exact x.point
  | @next t ht r hr ih =>
    change x.OrdinaryAt l ⊕ N.X.Job at t
    cases t with
    | inl v =>
      change r ∈ (asked N h P f e v).flatMap
        (fun q => (legs N h v q).visits (x.supply P f e)) at hr
      obtain ⟨q,hq,hv⟩ := List.mem_flatMap.mp hr
      exact ord v ht ih q hq r hv
    | inr v => exact aux v ht ih r hr
end Job

end GI.LogSquared.Wide.Wire
end
