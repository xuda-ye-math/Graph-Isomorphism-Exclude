module

public import Isomorphism.LogSquared.LiveRAM.Projection
public import Isomorphism.LogSquared.LiveRAM.Vectors
public import Isomorphism.LogSquared.LiveRAM.Seed

@[expose] public section

/-! # Uniform replay after the interval test and the two payload decoders -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LivePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.Vector.Affine (Principal)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {ι : Type} {d : ι → ℕ} {C : ι → Contracts} {rest : ι → Bits}
open GI.RAM.Quartic
open GI.RAM.Quartic.Elimination (row)

def Vectors (d : ι → ℕ) (C : ι → Contracts) (rest : ι → Bits) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (p : β → Site d C), RawPlay.Read Δ p rest →
    (∀ i, ¬ (p i).only) → ∀ (v : ∀ i, (p i).q.frame.V)
    (hv : ∀ i, (p i).q.job.origin = some (v i)),
    (∀ i, v i ≠ 0) → (∀ i, (p i).q.job.target + v i ≠ 0) →
    Word Δ (fun i => row (p i).q.frame.coords.tests (v i)) →
    Word Δ (fun i => row (p i).q.frame.coords.tests ((p i).q.job.target + v i)) →
    (∀ i, (C (p i).i).linear (p i).v.x (p i).job (v i) (hv i) (p i).a (p i).s) →
    Plays Δ (fun i => (p i).s) (fun i => (p i).output)

def Seeds (d : ι → ℕ) (C : ι → Contracts) (rest : ι → Bits) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (p : β → Site d C), RawPlay.Read Δ p rest →
    (∀ i, ¬ (p i).only) → ∀ (z : ∀ i, (p i).q.job.Seed)
    (hn : ∀ i, ¬ Principal (p i).q.frame.action (p i).q.job.f),
    SeedData Δ p z →
    (∀ i, (C (p i).i).perfect (p i).v.x (p i).job (z i) (hn i) (p i).a (p i).s) →
    Plays Δ (fun i => (p i).s) (fun i => (p i).output)

theorem three (top : High d C rest) (lin : Vectors d C rest) (perf : Seeds d C rest) :
    CompactPlay.Three d (fun i => (C i).result) rest := by
  refine ⟨high top,?_,?_⟩
  · intro β Δ p data ha v hv eq left right
    exact lin p data ha v hv left right (origin data v hv eq) (target data v hv eq)
      fun i => linear (p i) (ha i) (v i) (hv i) (eq i)
  · intro β Δ p data ha z hn eq
    exact perf p data ha z hn (seed data z hn eq)
      fun i => perfect (p i) (ha i) (z i) (hn i) (eq i)

end GI.LogSquared.Wide.Wire.LivePlay
end
