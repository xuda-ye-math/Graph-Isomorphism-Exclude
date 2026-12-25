module

public import Isomorphism.LogSquared.FrameRAM.ScheduleScan

@[expose] public section

/-! # Retain all grade operations under extensions of the machine state -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open Blocks Blocks.Motion Blocks.Sections
namespace Bands
variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A G : α → Type} [∀ i, Ring (A i)] [∀ i, Group (G i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] {M : ∀ i, Layer (A i) (ZMod (p i)) (G i)}
    {d : ∀ i, Data (M i)}

open GI.LogSquared.FrameRAM.Splitting Splitting.Reduction
attribute [local instance] finiteResidue Multiplicity.via Multiplicity.tower
variable [∀ i, Finite (A i)] {N : ∀ i, Subgroup (G i)} [∀ i, (N i).Normal]
    [∀ i, Finite (G i)] {b : α → ℕ} {z : ∀ i, Record (M i) (N i) (b i)}
    {v : ∀ i, Stacks.Host (G i)}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace ScanData
variable (h : ScanData Γ z v)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    ScanData Δ (p := fun i => p (e i)) (A := fun i => A (e i)) (G := fun i => G (e i)) (M := fun i => M (e i))
      (N := fun i => N (e i)) (b := fun i => b (e i)) (fun i => z (e i)) (fun i => v (e i)) := by
  refine ⟨⟨h.access.band.pull inc,h.access.algebra.weaken inc,h.access.degree.weaken inc,
    h.access.source.weaken inc,h.access.target.weaken inc,?_,?_⟩,?_,?_⟩
  · intro γ Ω f j
    exact h.access.move (e := e ∘ f) ⟨j.port ∘ inc.port,fun k i =>
      (j.value (inc.port k) i).trans (inc.value k (f i))⟩
  · intro γ Ω f j
    exact h.access.twist (e := e ∘ f) ⟨j.port ∘ inc.port,fun k i =>
      (j.value (inc.port k) i).trans (inc.value k (f i))⟩
  · intro γ Ω f j
    exact h.list (e := e ∘ f) ⟨j.port ∘ inc.port,fun k i =>
      (j.value (inc.port k) i).trans (inc.value k (f i))⟩
  · intro γ Ω f j
    exact h.seeds (e := e ∘ f) ⟨j.port ∘ inc.port,fun k i =>
      (j.value (inc.port k) i).trans (inc.value k (f i))⟩

end ScanData
end Bands

end GI.LogSquared.FrameRAM
end
