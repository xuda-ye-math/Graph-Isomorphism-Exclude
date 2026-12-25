module

public import Isomorphism.LogSquared.LocalRAM.Invariant

@[expose] public section

/-!
# The visible input of a reached ordinary node

The root degree is available by context inclusion. The measured frame
is recovered from the selected node word. The path invariant is used
only to justify the register operations, never as machine data.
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

abbrev asInput {x : Job} (z : x.OrdinaryAt l) : StageInput :=
  ⟨x.d,x.hd,z.job,z.frame,z.exact,x.j.measure⟩

variable (N : ∀ t, Net.{i} (y t) main c w u l a b m)
    (h : ∀ t, Stair.Hard (y t).F (y t).hd c)
    (P : Projections c w) (f : Responses) (e : ℕ)
    (spec : ∀ t, ∀ z : (y t).OrdinaryAt l, Leg z → Script → Prop)

def AtFrames (Γ : Context α) : Prop :=
  ∀ {β : Type} {Δ : Context β} {g : β → α}, Inclusion Γ Δ g →
    ∀ (z : ∀ i, (y (g i)).OrdinaryAt l) (s : ∀ i, Leg (z i) → Script),
      (∀ i, Used (N (g i)) (h (g i)) P f e (.inl (z i))) →
      Pass.Screen Δ (fun i => asInput (z i)) →
      (∀ i, ∀ q ∈ asked (N (g i)) (h (g i)) P f e (z i), spec (g i) (z i) q (s i q)) →
      Plays Δ (fun i => transcript (N (g i)) (h (g i)) P f e (z i) (s i))
        (fun i => value (N (g i)) (h (g i)) P f e (z i))

theorem uniform_frames (hy : Reads Γ y) (frames : ∀ t, Frames (N t) (h t) P f e)
    (run : AtFrames N h P f e spec Γ) :
    Stack.Uniform Γ (fun t => localRule (N t) (h t) P f e (spec t)) := by
  intro β Δ g inc input log out valid hw
  choose z s use good start path stop using valid
  have screen := Pass.Screen.parse (x := fun i => asInput (z i)) (hy.degree.weaken inc)
    (hw.congr start) (fun i => (z i).positive) (fun i => frames (g i) (z i) (use i))
  exact (run inc z s use screen good).congr (fun i => (path i).symm) (fun i => (stop i).symm)
end Job

end GI.LogSquared.Wide.Wire
end
