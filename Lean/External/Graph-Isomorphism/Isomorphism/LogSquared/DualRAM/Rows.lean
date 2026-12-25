module

public import Isomorphism.LogSquared.DualRAM.Letters
public import GIMachine.Quartic.Elimination.Fixed
public import GIMachine.Quartic.Affine.Nonunit.Witness

@[expose] public section

/-! # Prime-field equations for a dual line over the supplied field -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.ShortDual

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.LogSquared.StraightLine
open GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative (Data Inversion)
open scoped _root_.Classical commutatorElement

open GI.Vector.Coordinates.Alternating
open Module

open GI.FiniteAlgebra.Transport
open Cut

namespace SlotInput

variable (z : SlotInput) (s : Fin (z.j+1))

def action : LinearRight (ZMod z.p) z.board.group (Dual z.F z.V) where
  act g := z.board.mat g⁻¹
  act_one v := by rw [inv_one,z.board.unit]; rfl
  act_mul g h v := by rw [mul_inv_rev,z.board.product]; rfl

def matrix (k : Fin (total s)) : z.board.group :=
  z.L.pair (σ s (three (test s k).1)) (σ s (three (test s k).2))

theorem pair (a b : z.A) : z.L.pair a b = ⁅z.image a,z.image b⁆ := by
  have e := z.L.pair_eq (z.lift a) (z.lift b)
  rw [z.correct,z.correct] at e
  exact e

def checks := List.ofFn fun k => (z.matrix s k)⁻¹

theorem length : (z.checks s).length = total s := List.length_ofFn

theorem act_at (k : Fin (z.checks s).length) :
    z.action.act ((z.checks s).get k) =
      z.board.mat (z.matrix s (Fin.cast (z.length s) k)) := by
  have e : (z.checks s).get k = (z.matrix s (Fin.cast (z.length s) k))⁻¹ := by
    rw [List.get_eq_getElem]
    exact List.getElem_ofFn (f := fun i => (z.matrix s i)⁻¹) k.isLt
  change z.board.mat ((z.checks s).get k)⁻¹ = _
  rw [e,inv_inv]

def rows := fixedRows z.action z.c (z.checks s) []

theorem rows_iff (h : s.val = z.j ∨ s.val + 5 ≤ z.j) (φ : Dual z.F z.V) :
    φ ∈ rowSpan (ZMod z.p) (z.rows s) ↔ Line z.ρ (unused (B s)) φ := by
  have valid : Nat.card (X s) = 0 ∨ 5 ≤ Nat.card (X s) := by
    rw [cardX,width]; omega
  have nil : rowSpan (ZMod z.p) ([] : List (Dual z.F z.V)) = ⊥ := by simp [rowSpan]
  rw [rows,fixedRows_correct,line_iff_equations z.ρ (σ s) valid,equations_zero]
  simp only [nil,Submodule.mem_bot,sub_eq_zero]
  constructor
  · intro fix t
    obtain ⟨i,rfl⟩ := (test s).surjective t
    have u := fix (z.matrix s i)⁻¹ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    change z.board.mat ((z.matrix s i)⁻¹)⁻¹ φ = φ at u
    rw [inv_inv] at u
    exact u
  intro eq g hg
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
  change z.board.mat ((z.matrix s i)⁻¹)⁻¹ φ = φ
  rw [inv_inv]
  exact eq (test s i)

end SlotInput

end GI.LogSquared.ShortDual
end
