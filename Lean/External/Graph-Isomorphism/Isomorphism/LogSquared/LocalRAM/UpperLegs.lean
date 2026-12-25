module

public import Isomorphism.LogSquared.LocalRAM.Pending

@[expose] public section

/-!
# Removing all four upper cases from the leg obligations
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

variable (B : Pass.Policy)

abbrev LegOK (q : Leg z) : Prop :=
  Covered N h E P f e z (legs N h z q) (B.leg (asInput z) q)

variable (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (he : B.upper = Exit.accepts x.d)

include hf he

theorem direct_ok : LegOK N h E P f e z B (.direct (.layer .upper)) := by
  unfold LegOK legs
  dsimp only [Track.Pending.choose]
  apply pending_covered N h E P f e z hf
  intro y s hs
  simp only [Pass.Policy.leg,Pass.Policy.late,he,Exit.accepts]
  exact ⟨by trivial,hs⟩

theorem paired_ok (p : (asInput z).Pair) (r : (asInput z).Twin true p) :
    LegOK N h E P f e z B (.direct (.layer (.paired p r))) := by
  unfold LegOK legs
  dsimp only [Track.Pending.choose]
  apply pending_covered N h E P f e z hf
  intro y s hs
  simp only [Pass.Policy.leg,Pass.Policy.late,he,Exit.accepts]
  exact ⟨by trivial,hs⟩

variable (v' : GeneratorCoset z.frame.Fiber)

theorem copy_direct_ok : LegOK N h E P f e z B (.double v' (.layer .upper)) := by
  unfold LegOK legs
  dsimp only [Track.Pending.choose]
  apply pending_covered N h E P f e z hf
  intro y s hs
  simp only [Pass.Policy.leg,Pass.Policy.late,he,Exit.accepts]
  exact ⟨by trivial,hs⟩

theorem copy_paired_ok (p : ((asInput z).double v').Pair)
    (r : ((asInput z).double v').Twin true p) :
    LegOK N h E P f e z B (.double v' (.layer (.paired p r))) := by
  unfold LegOK legs
  dsimp only [Track.Pending.choose]
  apply pending_covered N h E P f e z hf
  intro y s hs
  simp only [Pass.Policy.leg,Pass.Policy.late,he,Exit.accepts]
  exact ⟨by trivial,hs⟩

end Job

end GI.LogSquared.Wide.Wire
end
