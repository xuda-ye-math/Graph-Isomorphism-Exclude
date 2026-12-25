module

public import Isomorphism.LogSquared.FrameRAM.LocalPanelAccess

@[expose] public section

/-! # Primal and dual fixed-point tests in terminal panels -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service
namespace Panel
variable {r W u : α → ℕ} {v : α → Node} {p : ∀ i, Panel (v i) (r i) (W i) (u i)}
variable (h : ListRead Γ (fun i => (p i).stock.pool))
include h

theorem tests :
    Numbered.Tables (PassiveView.targets (fun i => (p i).view) (fun i => (p i).order)) Γ
      (fun i => (p i).order) (fun i => (p i).ink) := by
  refine ⟨(lengths h).1,(lengths h).2,?_,?_,?_⟩
  · intro β Δ e inc j hj
    exact (get h inc j hj).toRead.one
  · intro β Δ e inc x hj hx g hg
    have d := (get h inc (fun i => (x i).1) hj).toRead
    let y : ∀ i, ((p (e i)).stock.back (x i).1).space.G := fun i => g i
    have hy : Label Δ (a := fun i => ((p (e i)).stock.back (x i).1).space) y := hg
    exact d.image (Δ := Δ) (e := id) ⟨id,fun _ _ => rfl⟩
      (fun i => (g i)⁻¹) (d.inv (g := y) hy) (fun i => (x i).2) (fun i => (x i).2) hx hx
  · intro β Δ e inc x hj hx g hg
    have d := get h inc (fun i => (x i).1) hj
    let y : ∀ i, ((p (e i)).stock.back (x i).1).space.G := fun i => g i
    have hy : Label Δ (a := fun i => ((p (e i)).stock.back (x i).1).space) y := hg
    apply (d.fixed (g := y) (fun i => (x i).2) hx hy).congr
    intro i
    let s := ((p (e i)).stock.back (x i).1).space
    change bit ((s.act (g i)).toLinearMap.dualMap (x i).2 = (x i).2) =
      bit ((s.act (((g i)⁻¹)⁻¹)).toLinearMap.dualMap (x i).2 = (x i).2)
    exact congrArg (fun y : s.G => bit ((s.act y).toLinearMap.dualMap (x i).2 = (x i).2))
      (inv_inv (show s.G from g i)).symm

end Panel
end Local

end Node

end GI.LogSquared.FrameRAM
end
