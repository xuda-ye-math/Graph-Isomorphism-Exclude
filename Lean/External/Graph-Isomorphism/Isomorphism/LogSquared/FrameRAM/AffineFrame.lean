module

public import Isomorphism.LogSquared.FrameRAM.AffineJob

@[expose] public section

/-! # Read endpoints and the full motion before passing to the quotient -/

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

variable {u : ∀ i, Stacks.Host (G i)}

structure Frame (Γ : Formula.Context α) (d : ∀ i, Data (M i))
    (u : ∀ i, Stacks.Host (G i)) : Prop where
  band : Visible Γ d
  degree : Num Γ (fun i => (u i).degree)
  source : Word Γ (fun i => vector (d i).base (M i).point)
  target : Word Γ (fun i => vector (d i).base (M i).target)
  move : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, G (e i), Scan.Table Δ (fun i => (u (e i)).act (g i)) →
    ∀ x : ∀ i, (M (e i)).W, Word Δ (fun i => vector (d (e i)).base (x i)) →
      Word Δ (fun i => vector (d (e i)).base ((M (e i)).action.act (g i) (x i)))

namespace Frame
variable (h : Frame Γ d u)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Frame Δ (fun i => d (e i)) (fun i => u (e i)) := by
  refine ⟨h.band.pull inc,h.degree.weaken inc,h.source.weaken inc,h.target.weaken inc,?_⟩
  intro γ Ω f j
  exact h.move (e := e ∘ f) ⟨j.port ∘ inc.port,fun k z =>
    (j.value (inc.port k) z).trans (inc.value k (f z))⟩

theorem action (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (u i).act (g i))) :
    Map Γ (fun i => (d i).base) (fun i => (d i).base)
      (fun i => ((M i).action.act (g i)).toLinearMap) := by
  have s := h.band.base
  refine ⟨s,s,s.collect _ _ ?_⟩
  let n := fun i => (d i).n
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact h.move inc (fun z => g z.1) (hg.liftFin n) (fun z => (d z.1).base z.2)
    ((s.liftFin n).entry Sigma.snd (Num.finIndex Γ n))

end Frame
end Bands

end GI.LogSquared.FrameRAM
end
