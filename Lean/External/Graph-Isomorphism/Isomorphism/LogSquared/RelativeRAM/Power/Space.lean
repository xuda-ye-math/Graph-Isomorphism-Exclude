module

public import Isomorphism.LogSquared.RelativeRAM.Power.Move

@[expose] public section

/-! # A uniform register for a decreasing tower with arbitrary initial cells -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
def extent (x : Fiber) (n : ℕ) := x.s^2 + x.s + n + 16

variable {x : Fiber} {V : ℕ}

namespace State
variable (u : State x V)

abbrev atStep (k : ℕ) := next^[k] u
abbrev last := u.atStep u.n
abbrev script (j : Fin u.n) := (u.atStep j.val).emit

theorem packet_le {n : ℕ} (le : u.n ≤ n) (small : SmallCells x.s u.M) :
    u.packetOf.encode.length ≤ extent x n ^ 14 := by
  have low : 16 ≤ extent x n := Nat.le_add_left _ _
  have hs : x.s+1 ≤ extent x n := by unfold extent; omega
  refine (Nat.le_add_left _ 16).trans (Tables.Size.packet _ low hs ?_ ?_ ?_)
  · change u.n + 1 ≤ extent x n
    unfold extent
    omega
  · change (columns x.D.base u.ρ).length ≤ _
    rw [GI.Graph.FirstPlans.Frame.Layers.columns,List.length_map]
    exact x.D.length.trans (by unfold extent; omega)
  intro i j b hb
  change (u.M i j).map (GeneratorCoset.project _) = some b at hb
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hb
  change (a.generators.map _).length ≤ _
  rw [List.length_map]
  exact Size.up ((by decide : 2 ≤ 16).trans low) ((small i j a ha).trans
    (Nat.pow_le_pow_left ((Nat.le_succ _).trans hs) 2)) (by decide)

theorem budget (k : ℕ) :
    let y := u.atStep k
    y.n ≤ u.n ∧ (plan y.T).length ≤ (plan u.T).length ∧
      y.input.length ≤ u.input.length + extent x u.n ^ 14 := by
  induction k with
  | zero => exact ⟨le_rfl,le_rfl,Nat.le_add_right _ _⟩
  | succ k ih =>
    rw [atStep,Function.iterate_succ_apply']
    let y := u.atStep k
    change y.next.n ≤ _ ∧ (plan y.next.T).length ≤ _ ∧ y.next.input.length ≤ _
    by_cases h : 2 ≤ y.n
    · obtain ⟨z,e⟩ := y.move h
      have hn : z.n ≤ u.n := (congrArg State.n e).ge.trans ih.1
      have hp : (plan z.start.T).length ≤ (plan u.T).length := e ▸
        (show (plan y.T).length ≤ _ from ih.2.1)
      change (Driver.frame (legend z.p) ++ plan z.up).length ≤ _ at hp
      rw [List.length_append] at hp
      have ht := (Nat.le_add_left _ _).trans hp
      have hm := z.decrease.le.trans hn
      rw [e]
      refine ⟨hm,ht,?_⟩
      have hc := z.finish.packet_le hm z.compact
      change z.finish.input.length ≤ _
      simp only [input,List.length_append,Driver.frame_length]
      change (plan z.finish.T).length ≤ _ at ht
      omega
    rw [(y.terminal h).1]
    exact ih

end State

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
