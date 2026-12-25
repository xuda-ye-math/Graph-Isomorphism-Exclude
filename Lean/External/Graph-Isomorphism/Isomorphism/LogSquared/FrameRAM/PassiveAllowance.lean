module

public import Isomorphism.LogSquared.FrameRAM.PassiveLast

@[expose] public section

/-! # Carry one original allowance through restriction, deletion and product changes -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.LogSquared.Positions GI.LogSquared.Models
variable {s w : Profile} {t W j : ℕ} {v : Node}

variable {B : ℕ}

def roundSize : ℕ → ℕ
  | 0 => 9
  | j+1 => (widthRate + radiusRate^2) * roundSize j

def roundScan : ℕ → ℕ
  | 0 => passiveRate
  | j+1 => changedRate * roundSize j

structure Budgeted (t W B j : ℕ) (s : Profile) : Prop extends Round t W j s where
  size : s.P.widthSum + s.z.r^2 ≤ roundSize j * B
  price : scanBits s.z ≤ roundScan j * B

theorem Budgeted.thin (h : Budgeted t W B j s) (d : s.Restricts w) : Budgeted t W B j w := by
  have g := h.toRound.thin d
  obtain ⟨J,hJ,rfl⟩ := d
  exact ⟨g,h.size,h.price⟩

theorem Budgeted.erase (h : Budgeted t W B j s) (d : s.Deletes w) : Budgeted t W B j w := by
  have g := h.toRound.erase d
  obtain ⟨D,J,hJ,rfl⟩ := d
  exact ⟨g,(Nat.add_le_add_right (width_without s.P D) _).trans h.size,h.price⟩

open DualAxis

theorem PassiveView.Chart.beginRound {r k : ℕ} {b : PassiveView v r W} (m : b.Chart)
    (hs : k ≤ 2^r) (hw : W ≤ k*r) :
    Budgeted (Passive.eighth (terminalRadius r W)) b.family.widthSum (W+r^2) 0 m.node.profile := by
  refine ⟨m.start,?_,b.scan hs hw⟩
  rw [roundSize,mul_add]
  exact Nat.add_le_add (b.bound.trans (Nat.le_mul_of_pos_left _ (by decide)))
    (terminal_square b.pos hs hw)

end Node

end GI.LogSquared.FrameRAM
end
