module

public import Isomorphism.LogSquared.LocalRAM.MeetingSuffix

@[expose] public section

/-! # Exact expanded seed and preservation before changing the accounting bounds -/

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


open Sweep GI.Faithful.Linked GI.Faithful.Ordinary.Frame.Mixed

namespace Late

variable {size work calls : ℕ}
    (U : Focused.Early.Space x.F c w u size l)
    (T : Focused.TablesAt x.F c w u size work calls) (fee : ℕ)
    (entry : z.frame.Entry H) (ht : H.Exact)
    (pair : GeneratorCoset (v.cover.group × v.cover.group))
    (he : 0 < l) (extra : N.X.Job → Prop)

local notation "ρ" => run N h E P f e z U T fee entry ht pair
local notation "Λ₀" => station N h E P f e U T fee
local notation "σ" => H.lateStage ht

abbrev expanded :=
  Joined.expanded main z entry ((ρ).ord main) U T fee (ordinaryCalls N h z) x.hd he a
    (H.lateStage ht) pair

theorem expanded_keeps : Keeps N h P f e z extra (expanded N h E P f e z U T fee entry ht pair he) := by
  unfold expanded Joined.expanded
  apply compare_keeps

set_option maxHeartbeats 600000 in
theorem expanded_reply (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) :
    Covered N h E P f e z (expanded N h E P f e z U T fee entry ht pair he)
      ((Λ₀).expanded main (ρ).row) := by
  unfold expanded Joined.expanded
  apply Local.Supports.imp (compare_reply N h E P f e z U T fee entry he
    ((σ).source pair) ((σ).contains pair) ((σ).left pair) ((σ).right pair)
    ((σ).left_aligned pair) ((σ).right_aligned pair) ((σ).twist pair) ((ρ).ord main) hf)
  rintro out s ⟨t,hs,ht'⟩
  have h₁ := ending_suffix N h E P f e z U T fee entry ht pair (ρ).settled out t ht'
  obtain ⟨rest,hr,ret⟩ := (ρ).pending (ρ).settled out t h₁
  refine ⟨address z entry ht pair,rest,rfl,?_,ret⟩
  rw [hs,hr,← List.append_assoc]
  rfl

end Late

end Job

end GI.LogSquared.Wide.Wire
end
