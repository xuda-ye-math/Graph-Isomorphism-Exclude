module

public import Isomorphism.LogSquared.FrameRAM.BandLifts

@[expose] public section

/-! # The coefficient action and inherited motion in the computed basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.Common Blocks Blocks.Sections
namespace Bands

open GI.LogSquared.Wide.Wire.CoordinatePlay
variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A G : α → Type} [∀ i, Ring (A i)] [∀ i, Group (G i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] {M : ∀ i, Layer (A i) (ZMod (p i)) (G i)}
    {d : ∀ i, Data (M i)}

namespace Visible
variable (h : Visible Γ d)
include h

theorem scalar (a : ∀ i, A i)
    (ha : Word Γ (fun i => vector (d i).algebra (a i)))
    (v : ∀ i, Motion.band (M i)) (hv : Word Γ (fun i => vector (d i).basis (v i))) :
    Word Γ (fun i => vector (d i).basis (a i • v i)) := by
  have inc : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  exact h.lower (fun i => a i • (d i).raise (v i)) _ (fun i => (d i).scalar (a i) (v i))
    (h.mul inc a (fun i => (d i).raise (v i)) ha (h.raise v hv))

theorem move (g : ∀ i, G i)
    (act : ∀ x : ∀ i, (M i).W, Word Γ (fun i => vector (d i).base (x i)) →
      Word Γ (fun i => vector (d i).base ((M i).action.act (g i) (x i))))
    (v : ∀ i, Motion.band (M i)) (hv : Word Γ (fun i => vector (d i).basis (v i))) :
    Word Γ (fun i => vector (d i).basis ((Motion.bandAction (M i)).act (g i) (v i))) :=
  h.lower _ _ (fun i => (d i).move (g i) (v i)) (act _ (h.raise v hv))

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Visible Δ (fun i => d (e i)) := by
  refine ⟨h.algebra.weaken inc,h.base.weaken inc,h.jac.weaken inc,h.rows.weaken inc,?_⟩
  intro γ Ω f j
  exact h.mul (e := e ∘ f) ⟨j.port ∘ inc.port,fun k z =>
    (j.value (inc.port k) z).trans (inc.value k (f z))⟩

end Visible
end Bands

end GI.LogSquared.FrameRAM
end
