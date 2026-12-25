module

public import Isomorphism.LogSquared.DualRAM.Rows

@[expose] public section

/-! # An exact success predicate on the first set of each size -/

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

def witness := GI.FiniteAlgebra.Nonunit.witness z.c (z.rows s)

def good : Prop := (s.val = z.j ∨ s.val + 5 ≤ z.j) ∧ z.witness s ≠ none

theorem returned (h : z.good s) :
    ∃ φ : Dual z.F z.V, z.witness s = some φ ∧ φ ≠ 0 ∧ Line z.ρ (unused (B s)) φ := by
  obtain ⟨φ,hφ⟩ := Option.ne_none_iff_exists'.mp h.2
  obtain ⟨row,nz⟩ := GI.FiniteAlgebra.Nonunit.witness_some z.c (xs := z.rows s) hφ
  exact ⟨φ,hφ,nz,(z.rows_iff s h.1 φ).mp (Submodule.subset_span row)⟩

theorem accepts (valid : s.val = z.j ∨ s.val + 5 ≤ z.j) (φ : Dual z.F z.V)
    (nz : φ ≠ 0) (line : Line z.ρ (unused (B s)) φ) : z.good s := by
  refine ⟨valid,fun fail => nz ?_⟩
  have row := (z.rows_iff s valid φ).mpr line
  rw [GI.FiniteAlgebra.Nonunit.witness_none z.c (xs := z.rows s) fail] at row
  exact row

def price {n : ℕ} (k : Fin (n+1)) := 2^k.val * n.choose k.val

theorem sufficient (eligible : z.slot.eligible s.val) :
    z.good s ∧ price s ≤ z.dim ^ 32 := by
  have h := (z.slot.test (B s)).mp (by erw [cardB]; exact eligible)
  have card : Nat.card z.slot.Ω = z.j := Nat.card_fin z.j
  erw [card,cardB] at h
  obtain ⟨valid,small,φ,nz,line⟩ := h
  exact ⟨z.accepts s valid φ nz line,small⟩

theorem small_good : ∃ k, z.good k ∧ price k ≤ z.dim ^ 32 := by
  have u : z.slot.width ≤ z.j :=
    z.slot.width_le.trans (Nat.card_fin z.j).le
  exact ⟨⟨_,Nat.lt_succ_of_le u⟩,z.sufficient _ z.slot.chosen⟩

end SlotInput

end GI.LogSquared.ShortDual
end
