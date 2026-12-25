module

public import Isomorphism.LogSquared.RawRAM.Residual

@[expose] public section

/-! # Small jobs, completed probes and residual equations -/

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

def Small (B : ι → Pass.Policy) (extra : ι → Bits) (k : ℕ) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (c : β → Call B), Visible Δ c extra →
    (∀ i, (c i).fits k) → Word Δ (fun i => (c i).output)

def Large (B : ι → Pass.Policy) (extra : ι → Bits) (k : ℕ) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (c : β → Call B), Visible Δ c extra →
    (∀ i, ¬ (c i).fits k) → ∀ (z : ∀ i, (c i).Shape) (w : ∀ i, (c i).WideOrbit),
    (∀ i, (c i).screen.out = .inr (z i,⟨w i⟩)) →
    Word Δ (fun i => (c i).shape (z i)) →
    Plays Δ (fun i => (c i).s) (fun i => (c i).output)

theorem screened (large : Large B extra k) (stop : ∀ c : Call B, c.Stops k)
    (c : α → Call B) (v : Visible Γ c extra) (hl : ∀ i, ¬ (c i).fits k) :
    Plays Γ (fun i => (c i).s) (fun i => (c i).output) := by
  have data := v.summary
  apply Plays.ifTest (pending_test c data)
  · intro β g yes
    choose z w he using fun i => (c (g i)).residual (yes i)
    apply large _ (v.reindex g) (fun i => hl (g i)) z w he
    apply ((data.reindex g).drop (Num.const _ 1)).congr
    intro i
    rw [Function.comp_apply,(c (g i)).body (z i) (w i) (he i)]
    rfl
  · intro β g no
    have eq (i) := (c (g i)).stopped (stop _) (hl _) (no i)
    apply (Plays.done ((data.reindex g).drop (Num.const _ 1))).congr
    · exact fun i => (eq i).1.symm
    · intro i
      rw [Function.comp_apply,(eq i).2]
      rfl

end GI.LogSquared.Feedback.RawPlay
end
