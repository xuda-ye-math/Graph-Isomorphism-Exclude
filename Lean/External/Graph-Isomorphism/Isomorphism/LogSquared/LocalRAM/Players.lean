module

public import Isomorphism.LogSquared.LocalRAM.Uniform
public import Isomorphism.LogSquared.LocalRAM.Both
public import Isomorphism.LogSquared.LocalRAM.Apply

@[expose] public section

/-!
# Uniform ordinary replay from reached request implementations

All three players operate over the same original context. Correctness
of the mathematical answers is derived from the faithful response
service and is required only along the path of a reached ticket.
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

open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput


variable (N : ∀ t, Net.{i} (y t) main c w u l a b m)
    (h : ∀ t, Stair.Hard (y t).F (y t).hd c)
    (P : Projections c w) (f : Responses) (e : ℕ) (B : α → Pass.Policy)

def policyAt (t : α) (z : (y t).OrdinaryAt l) (q : Leg z) (s : Script) : Prop :=
  (B t).leg (asInput z) q (supplied (N t) (h t) P f e z q) s

variable (hf : ∀ d hd (v : Faithful.Input d), v.Good (f d hd v))
    (rows : Pass.RowPlayer Γ B) (up : Pass.UpperPlayer Γ B) (aff : Pass.AffinePlayer Γ B)

include hf rows up aff

theorem at_players : AtFrames N h P f e (policyAt N h P f e B) Γ := by
  intro β Δ g inc z s _ vis good
  refine Pass.Early.play rows (Pass.Late.play rows up aff) inc vis (fun i => (z i).positive)
    (fun i => (N (g i)).fee (z i))
    (fun i => supplied (N (g i)) (h (g i)) P f e (z i)) s ?_
  exact fun i q hq => ⟨leg_good (N (g i)) (h (g i)) P f e (z i) hf q hq,good i q hq⟩

theorem uniform_players (hy : Reads Γ y) (frames : ∀ t, Frames (N t) (h t) P f e) :
    Stack.Uniform Γ (fun t => localRule (N t) (h t) P f e (policyAt N h P f e B t)) :=
  uniform_frames N h P f e _ hy frames (at_players N h P f e B hf rows up aff)

end Job

end GI.LogSquared.Wide.Wire
end
