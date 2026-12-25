module

public import Isomorphism.LogSquared.LocalRAM.Bilateral

@[expose] public section

/-!
# The shortened and expanded row plans

The scale and the root measure stay with the parent for both exits.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.Faithful.Linked GI.Faithful.Ordinary.Frame

variable {d : ℕ} {g : Internal d} {R : Frame g} (hd : 5 ≤ d) (m : ℕ)
    (z : GeneratorCoset (g.cover.group × g.cover.group))

abbrev Initial (s : R.Stage false) :=
  GeneratorCoset ((Wide.Rows.left s z).Pairs (Wide.Rows.right s z))

def early (s : R.Stage false) : Plan (Initial z s) (Wide.Rows.Ticket s z)
    (Answer (s.G z × s.G z)) where
  target q := ⟨d,hd,q.job,q.frame,q.exact_frame,m⟩
  first := .first
  second := .second
  pull q := q.restore
  out := (Wide.Rows.left s z).recover (Wide.Rows.right s z)

abbrev Expanded (s : R.Stage true) := GeneratorCoset (s.PairedRows z)

def late (s : R.Stage true) (J : s.Joined z) : Plan (Expanded z s) J.Ticket
    (Answer (s.G z × s.G z)) where
  target q := ⟨d,hd,q.job,q.frame,q.exact_frame,m⟩
  first := .first
  second := .second
  pull q := q.restore
  out := (s.left z).returnPairs (s.right z)

end Bilateral
end GI.LogSquared.Wide.Wire
end
