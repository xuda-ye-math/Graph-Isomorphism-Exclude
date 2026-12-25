module

public import Isomorphism.LogSquared.RawRAM.Screen

@[expose] public section

/-! # Reading the inherited scale from the saved data -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide
variable {ι : Type} {B : ι → Pass.Policy}

def saved (scale : ℕ) (rest : Bits) := Codec.nat.put scale ++ rest

structure Visible (Γ : Formula.Context α) (c : α → Call B) (extra : ι → Bits) : Prop where
  header : Data Γ (fun i => (c i).v) (fun i => extra (c i).i)
  scale : Num Γ (fun i => (Scales.mk (c i).v.x.d).P)
  input : Word Γ (fun i => (c i).input)

variable {c : α → Call B} {extra : ι → Bits}

theorem visible {d : ι → ℕ} (eq : ∀ t : Call B, t.v.x.d = d t.i)
    (h : Data Γ (fun i => (c i).v)
      (fun i => saved (Scales.mk (d (c i).i)).P (extra (c i).i)))
    (hw : Word Γ (fun i => (c i).input)) :
    Visible Γ c extra := by
  obtain ⟨scale,rest⟩ := readNat h.saved
  refine ⟨⟨h.given,h.top,h.size,h.lower,h.upper,h.pair,h.job,rest⟩,?_,hw⟩
  exact scale.congr fun i => congrArg (fun n => (Scales.mk n).P) (eq (c i)).symm

namespace Visible

variable (v : Visible Γ c extra)
include v

theorem reindex {β : Type} (f : β → α) : Visible (Γ.reindex f) (fun i => c (f i)) extra :=
  ⟨unpack ((pack v.header).reindex f),v.scale.reindex f,v.input.reindex f⟩

theorem summary : Word Γ (fun i => (c i).summary) :=
  screen_word c v.input (cap_num c v.header v.scale)

end Visible

end GI.LogSquared.Feedback.RawPlay
end
