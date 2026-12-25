module

public import Isomorphism.LogSquared.FrameRAM.BandCut

@[expose] public section

/-! # Prime-coordinate input for an aligned band, with evaluation on arbitrary rows -/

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

structure Visible (Γ : Formula.Context α) (d : ∀ i, Data (M i)) : Prop where
  algebra : Shown Γ (fun i => (d i).algebra)
  base : Shown Γ (fun i => (d i).base)
  jac : Word Γ (fun i => matrix (d i).algebra (d i).jac)
  rows : Word Γ (fun i => matrix (d i).base (d i).rows)
  mul : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (a : ∀ i, A (e i)) (v : ∀ i, (M (e i)).W),
    Word Δ (fun i => vector (d (e i)).algebra (a i)) →
    Word Δ (fun i => vector (d (e i)).base (v i)) →
    Word Δ (fun i => vector (d (e i)).base (a i • v i))

namespace Visible
variable (h : Visible Γ d)
include h

theorem operators :
    BlockRun.Operators (fun i => (axes (d i).base).tests)
      (fun i => (d i).jac) (fun _ a v => a • v) Γ := by
  refine ⟨Elimination.count h.jac,?_⟩
  intro β Δ e inc j hj v hv
  exact h.mul inc _ v ((h.algebra.weaken inc).get
    (l := fun i => (d (e i)).jac) (h.jac.weaken inc) j hj) hv

theorem cyclic (x : ∀ i, (M i).W)
    (hx : Word Γ (fun i => vector (d i).base (x i))) :
    Word Γ (fun i => matrix (d i).base ((d i).cyclic (x i))) := by
  let n := fun i => (d i).m
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact h.algebra.collect (fun i => (d i).base) (fun i => Data.evaluate (M := M i) (x i))
    (h.mul inc (fun z => (d z.1).algebra z.2) (fun z => x z.1)
      ((h.algebra.liftFin n).entry Sigma.snd (Num.finIndex Γ n)) (hx.liftFin n))

end Visible
end Bands

end GI.LogSquared.FrameRAM
end
