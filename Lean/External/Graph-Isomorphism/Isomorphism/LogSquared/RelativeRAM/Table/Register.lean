module

public import Isomorphism.LogSquared.RelativeRAM.Table.Descent

@[expose] public section

/-! # A register bound allowing a large initial cell -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

namespace Atlas.Board

variable {x : Atlas} {z : x.Task} (b : x.Board z) (main : GI.CFSG) (r : Rates)

theorem length (small : SmallCells x.s b.cell) : b.word.length ≤ (z.t.measure x.E.base)^14 := by
  have h := z.t.min_measure x.E.base
  have dim := z.t.header x.E.base
  have bound := b.bounded
  refine (Nat.le_add_left _ 16).trans ?_
  apply Size.packet b.table h
  · change x.s + 1 ≤ _
    omega
  · change b.n + 1 ≤ _
    omega
  · change (x.E.base.gens.map (x.E.base.action.prod b.action.toPerm)).length ≤ _
    rw [List.length_map]
    exact z.t.gens_le x.E.base
  intro i j c hc
  change (b.cell i j).map (GeneratorCoset.project x.E.base.action) = some c at hc
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hc
  change (a.generators.map x.E.base.action).length ≤ _
  rw [List.length_map]
  exact Size.up (by omega) ((small i j a ha).trans
    (Nat.pow_le_pow_left (show x.s ≤ z.t.measure x.E.base by omega) 2)) (by decide)

theorem raised (h : 2 ≤ b.n) :
    (b.rise main r h).word.length ≤ (z.t.measure x.E.base)^14 := by
  apply length
  change SmallCells x.s (x.X.output (b.stage main r h))
  intro i j
  change Compact x.s ((Series.matrix (b.pair main r h)).run x.X.f i j)
  erw [Series.matrix_apply x.X.f (b.pair main r h) i j]
  exact (VisibleTable.pair_trace x.E x.h x.fee x.X.f x.entry main z.he r z.hd x.hk b.invariant
    (b.parent h) (b.primitive h) (b.bounded.trans z.bound) b.cell x.env .work i j).2.1

abbrev state := (fun a : x.Board z => a.next main r)

theorem bounded_word (k : ℕ) :
    ((state main r)^[k] b).word.length ≤ b.word.length + (z.t.measure x.E.base)^14 := by
  induction k with
  | zero => exact Nat.le_add_right _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let a := (state main r)^[k] b
    change (a.next main r).word.length ≤ _
    by_cases h : 2 ≤ a.n
    · rw [next,dite_eq_left h]
      exact (a.raised main r h).trans (Nat.le_add_left _ _)
    rw [a.fixed main r h]
    exact ih

end Atlas.Board

end GI.LogSquared.Wide.Wire.RelativeRun
end
