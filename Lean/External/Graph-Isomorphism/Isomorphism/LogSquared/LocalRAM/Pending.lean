module

public import Isomorphism.LogSquared.LocalRAM.Supports

@[expose] public section

/-!
# Upper requests at all allowed copy counts

The same restoration theorem applies to the original frame, its
paired quotient and both quotients in the doubled frame.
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

open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.Tasks
variable {v : Internal x.d} {H : Frame v}

variable (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))

abbrev Covered {Y : Type} {ok : Y → Prop} {guard : Prop} {mass eqns cost calls : ℕ}
    (D : Fragment (ordinaryCalls N h z) Y ok guard mass eqns cost calls)
    (spec : Y → Script → Prop) : Prop :=
  Local.Supports (encoding N h E).wire (networkTree N h).program (x.supply P f e) D spec

include hf

theorem child_covered (t : Track.Child z H) :
    Covered N h E P f e z (restoreAt N h z t) (Exit.Matches (childInput (x := x) H t.exact)) :=
  restore_script N h E P f e z t hf

theorem pending_covered {n : ℕ} (edge : z.frame.UpperEdge H n) (hn : n ≤ 4)
    (work calls : ℕ) {spec : v.Reply → Script → Prop}
    (introSpec : ∀ y s, Exit.Matches (childInput (x := x) H (edge.exact z.exact)) y s → spec y s) :
    Covered N h E P f e z
      (Track.pendingUpper (ordinaryCalls N h z) main x.hd N.reserve (N.fee z) a work calls edge hn)
      spec := by
  unfold Covered Track.pendingUpper
  apply Local.Supports.price
  exact Local.Supports.imp (child_covered N h E P f e z hf (Track.upper_child edge hn)) introSpec

end Job

end GI.LogSquared.Wide.Wire
end
