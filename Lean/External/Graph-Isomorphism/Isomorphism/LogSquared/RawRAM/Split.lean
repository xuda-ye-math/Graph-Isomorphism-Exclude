module

public import Isomorphism.LogSquared.RawRAM.Pull

@[expose] public section

/-! # Top projection and the active equations suffice for every wide orbit -/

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

def Active (B : ι → Pass.Policy) (extra : ι → Bits) (k : ℕ) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (p : β → Pending B k), Read Δ p extra →
    (∀ i, ¬ (p i).only) → Plays Δ (fun i => (p i).s) (fun i => (p i).output)

def Projected (B : ι → Pass.Policy) (extra : ι → Bits) (k : ℕ) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (p : β → Pending B k), Read Δ p extra →
    ∀ only : ∀ i, (p i).only, Word Δ (fun i => (p i).projected (only i)) →
    ∃ a : ∀ i, ((p i).through (only i)).frame.Raw,
      (∀ i, (p i).a = ((p i).through (only i)).pull (a i)) ∧
      Plays Δ (fun i => (p i).s) (fun i => (p i).response (only i) (a i))

theorem large (top : Projected B extra k) (localCase : Active B extra k) :
    Large B extra k := by
  intro β Δ c data big z w he shape
  let p : β → Pending B k := fun i => ⟨c i,big i,z i,w i,he i⟩
  have h : Read Δ p extra := ⟨data,shape⟩
  apply Plays.ifTest data.only
  · intro δ g yes
    obtain ⟨a,eq,run⟩ := top _ (h.reindex g) yes (project (h.reindex g) yes)
    exact lift (h.reindex g) yes a eq run
  · exact fun g no => localCase _ (h.reindex g) no

theorem no_top (bound : ∀ p : Pending B k, 2 ^ p.v.x.F.topLog ≤ p.cap)
    (localCase : Active B extra k) : Large B extra k := by
  intro β Δ c data big z w he shape
  let p : β → Pending B k := fun i => ⟨c i,big i,z i,w i,he i⟩
  exact localCase p ⟨data,shape⟩ fun i h => ((p i).large_top h).not_ge (bound _)


end GI.LogSquared.Feedback.RawPlay
end
