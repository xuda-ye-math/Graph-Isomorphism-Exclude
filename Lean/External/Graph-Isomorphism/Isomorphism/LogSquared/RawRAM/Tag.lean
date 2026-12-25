module

public import Isomorphism.LogSquared.RawRAM.Split

@[expose] public section

/-! # Reading the active branch and its untagged payload -/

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

variable {extra : ι → Bits} {k : ℕ}

namespace Pending

variable (p : Pending B k)

def linear : Prop := ∃ v h, p.z = .linear v h
def payload := (p.shape p.z).drop 1

theorem tag : bit p.linear = (if (p.shape p.z).headD false then 0 else 1) := by
  unfold linear
  cases p.z with
  | linear v h => exact bit_true ⟨v,h,rfl⟩
  | perfect z hn =>
    apply bit_false
    rintro ⟨_,_,e⟩
    cases e

theorem seed (h : ¬ p.linear) : ∃ z hn, p.z = .perfect z hn := by
  unfold linear at h
  cases e : p.z with
  | linear v hv => exact (h ⟨v,hv,e⟩).elim
  | perfect z hn => exact ⟨z,hn,rfl⟩

end Pending

namespace Read

variable {p : α → Pending B k} (h : Read Γ p extra)
include h

theorem payload : Word Γ (fun i => (p i).payload) := h.shape.drop (Num.const Γ 1)

theorem tag : Num Γ (fun i => bit (p i).linear) := by
  apply (h.shape.iteTop (Word.const _ []) (Word.bit _ true)).length.congr
  intro i
  rw [(p i).tag]
  cases (p i).z <;> rfl

end Read

end GI.LogSquared.Feedback.RawPlay
end
