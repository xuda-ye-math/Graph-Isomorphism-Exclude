module

public import Isomorphism.LogSquared.LocalRAM.Network
public import Isomorphism.LogSquared.LocalRAM.Tag

@[expose] public section

/-!
# Ordinary and auxiliary obligations on the reached part of a network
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

abbrev Node := (networkTree N h).B.Node

def Used (z : Node N h) :=
  Reach (networkTree N h).program (x.supply P f e) (networkTree N h).root z

def Recorded (z : Node N h) (l : Script) : Prop :=
  let T := networkTree N h
  let g := x.supply (u := u) P f e
  Local.Record (encoding N h E).wire T.program g z (T.program.trace z g)
    ((T.program.execute z).requests g) l

def answerAt (z : Node N h) :=
  (encoding N h E).wire.result (networkTree N h).program (x.supply P f e) z

def OrdinaryScripts (R : Stack.Rule) : Prop :=
  ∀ z : x.OrdinaryAt l, Used N h P f e (.inl z) →
    ∃ s, Recorded N h E P f e (.inl z) s ∧
      R (Codec.nat.put x.j.measure ++ visiblePacket z.frame) s (answerAt N h E P f e (.inl z))

def ExtraScripts (R : Stack.Rule) (K : ℕ) : Prop :=
  ∀ z : N.X.Job, Used N h P f e (.inr z) →
    (E.input z).length + 1 ≤ K ∧ (answerAt N h E P f e (.inr z)).length ≤ K ∧
    ∃ s, Recorded N h E P f e (.inr z) s ∧ R (E.input z) s (answerAt N h E P f e (.inr z))

theorem at_nodes {R S : Stack.Rule} {K : ℕ}
    (hf : ∀ d h (u : Faithful.Input d), u.Good (f d h u))
    (ord : OrdinaryScripts N h E P f e R) (aux : ExtraScripts N h E P f e S K)
    (z : Node N h) (hz : Used N h P f e z) :
    Stack.Visited (encoding N h E).wire (networkTree N h).program (x.supply P f e)
      (Stack.dispatch R S) (x.workspace l + K) z := by
  cases z with
  | inl t =>
    obtain ⟨s,rec',ok⟩ := ord t hz
    exact rec'.visited ((message_size main t).trans (Nat.le_add_right _ _))
      ((answer_size main t _ (network_good N h P e hf (.inl t))).trans
        (Nat.le_add_right _ _)) ok
  | inr t =>
    obtain ⟨hi,ho,s,rec',ok⟩ := aux t hz
    exact rec'.visited (hi.trans (Nat.le_add_left _ _)) (ho.trans (Nat.le_add_left _ _)) ok

end Job

end GI.LogSquared.Wide.Wire
end
