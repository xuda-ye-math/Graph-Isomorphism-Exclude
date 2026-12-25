module

public import Isomorphism.LogSquared.FrameRAM.LocalPopulation
public import Isomorphism.LogSquared.FrameRAM.LocalLog
public import Isomorphism.LogSquared.FrameRAM.Amount

@[expose] public section

/-! # Recovering the local bit width from line incidence alone -/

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
namespace Space
variable (a : Space)

def probe : Fin a.degree :=
  ⟨if a.column 0 = 0 then if 1 < a.degree then 1 else 0 else 0,by
    have h : 0 < a.degree := List.length_pos_of_mem (a.vectors.all 0)
    split_ifs <;> omega⟩

abbrev sample := a.vectors.rows.get a.probe
abbrev base := max 2 (a.lineSize a.sample)
abbrev width := finrank a.F a.V * Nat.clog 2 (Nat.card a.F)

theorem nonzero (h : 1 < a.degree) : a.sample ≠ 0 := by
  intro e
  have q : a.column 0 = a.probe.val := e ▸ Roster.rank_at a.vectors a.probe
  change a.column 0 = (if a.column 0 = 0 then if 1 < a.degree then 1 else 0 else 0) at q
  split_ifs at q <;> omega

theorem dimensionAndWidth :
    Nat.clog a.base a.degree = finrank a.F a.V ∧
      Nat.clog a.base a.degree * Nat.clog 2 a.base = a.width := by
  have q : 1 < Nat.card a.F := Finite.one_lt_card
  by_cases h : 1 < a.degree
  · have b : a.base = Nat.card a.F := by
      rw [base,a.line_card _ (a.nonzero h),max_eq_right q]
    rw [b,a.size,Nat.clog_pow _ _ q]
    exact ⟨rfl,rfl⟩
  have z : finrank a.F a.V = 0 := by
    by_contra hn
    exact h (a.size ▸ one_lt_pow₀ q hn)
  rw [a.size,z,pow_zero,Nat.clog_one_right]
  simp [width,z]

end Space
end Local

end Node

end GI.LogSquared.FrameRAM
end
