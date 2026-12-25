module

public import Isomorphism.LogSquared.RawRAM.Tag

@[expose] public section

/-! # The two active cases with explicit nonzero and nonprincipal witnesses -/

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

open GI.Vector.Affine (Principal)

def Linear (B : ι → Pass.Policy) (extra : ι → Bits) (k : ℕ) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (p : β → Pending B k), Read Δ p extra →
    (∀ i, ¬ (p i).only) → ∀ (v : ∀ i, (p i).q.frame.V)
    (hv : ∀ i, (p i).q.job.origin = some (v i)),
    (∀ i, (p i).z = .linear (v i) (hv i)) →
    (∀ i, v i ≠ 0) → (∀ i, (p i).q.job.target + v i ≠ 0) →
    Plays Δ (fun i => (p i).s) (fun i => (p i).output)

def Perfect (B : ι → Pass.Policy) (extra : ι → Bits) (k : ℕ) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (p : β → Pending B k), Read Δ p extra →
    (∀ i, ¬ (p i).only) → ∀ (z : ∀ i, (p i).q.job.Seed)
    (hn : ∀ i, ¬ Principal (p i).q.frame.action (p i).q.job.f),
    (∀ i, (p i).z = .perfect (z i) (hn i)) →
    Plays Δ (fun i => (p i).s) (fun i => (p i).output)

theorem active_cases (lin : Linear B extra k) (perf : Perfect B extra k) :
    Active B extra k := by
  intro β Δ p data no
  apply Plays.ifTest data.tag
  · intro δ g hl
    choose v hv eq using fun i => show ∃ v h, (p (g i)).z = .linear v h from hl i
    have nz (i) := (p (g i)).wide.moving Equations.cap_pos (v i) (hv i)
    exact lin _ (data.reindex g) (fun i => no (g i)) v hv eq
      (fun i => (nz i).1) (fun i => (nz i).2)
  · intro δ g hp
    choose z hn eq using fun i => (p (g i)).seed (hp i)
    exact perf _ (data.reindex g) (fun i => no (g i)) z hn eq

end GI.LogSquared.Feedback.RawPlay
end
