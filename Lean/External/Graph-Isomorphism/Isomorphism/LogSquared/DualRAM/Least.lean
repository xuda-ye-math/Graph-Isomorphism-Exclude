module

public import Isomorphism.LogSquared.DualRAM.Admissible

@[expose] public section

/-! # Minimizing the public cost over all subsets and all successful widths -/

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

def best := z.good s ∧ ∀ t, z.good t → price s ≤ price t

theorem exists_best : ∃ t, z.best t := by
  obtain ⟨k,hk,_⟩ := z.small_good
  let f := Finset.univ.filter z.good
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image f price
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ k,hk⟩⟩
  exact ⟨t,(Finset.mem_filter.mp ht).2,fun u hu =>
    hmin u (Finset.mem_filter.mpr ⟨Finset.mem_univ u,hu⟩)⟩

def pool := Finset.univ.filter z.best

theorem nonempty_pool : z.pool.Nonempty := by
  obtain ⟨s,hs⟩ := z.exists_best
  exact ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ s,hs⟩⟩

def chosen := z.pool.min' z.nonempty_pool

theorem optimal : z.best z.chosen := (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

theorem leftmost (lt : s.val < z.chosen.val) : ¬z.best s := by
  intro h
  have le : z.chosen ≤ s :=
    Finset.min'_le z.pool s (Finset.mem_filter.mpr ⟨Finset.mem_univ s,h⟩)
  exact lt.not_ge le

theorem small : price z.chosen ≤ z.dim ^ 32 := by
  obtain ⟨u,ok,small⟩ := z.small_good
  exact (z.optimal.2 u ok).trans small

/-- The comparator ranges over arbitrary subsets, not just the first segment
tested by the machine. A strictly cheaper candidate already meets the
numerical threshold in the prescribed-set lemma. -/
theorem minimum (D : Finset (Fin z.j)) (h : D.card = z.j ∨ D.card + 5 ≤ z.j)
    (φ : Dual z.F z.V) (nz : φ ≠ 0) (line : Line z.ρ (unused D) φ) :
    price z.chosen ≤ 2^D.card * z.j.choose D.card := by
  by_contra! cheaper
  let t : Fin (z.j+1) := ⟨D.card,by omega⟩
  have hD : z.slot.eligible t.val := by
    have card : Nat.card z.slot.Ω = z.j := Nat.card_fin z.j
    apply (z.slot.test D).mpr
    rw [card]
    exact ⟨h,cheaper.le.trans z.small,φ,nz,line⟩
  exact cheaper.not_ge (z.optimal.2 t (z.sufficient t hD).1)

end SlotInput

end GI.LogSquared.ShortDual
end
