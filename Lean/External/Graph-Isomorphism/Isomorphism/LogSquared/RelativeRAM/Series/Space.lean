module

public import Isomorphism.LogSquared.RelativeRAM.Series.Fuel

@[expose] public section

/-! # A fixed workspace shared by the uncompressed root and every shorter suffix -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

def extent (x : Fiber) := allowance x ^ 4 + 16
def room (x : Fiber) (root : ℕ) := root + extent x ^ 14 + allowance x ^ 8

namespace Node
variable {x : Fiber} (u : Node x)

theorem frame_le : (Driver.frame u.series).length ≤ u.input.length := by
  rw [input,List.length_append]
  exact Nat.le_add_right _ _

theorem packet_le (small : SmallCells x.s u.M) : u.table.encode.length ≤ extent x ^ 14 := by
  have low : 16 ≤ extent x := Nat.le_add_left _ _
  have h₂ := (by decide : 2 ≤ 16).trans low
  have hs := (degree x).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have hs' := hs.trans (Nat.le_add_right _ 16)
  refine (Nat.le_add_left _ 16).trans (Tables.Size.packet _ low hs' ?_ ?_ ?_)
  · exact Nat.add_le_add u.rows (by decide)
  · change (columns x.D.base u.ρ).length ≤ _
    rw [GI.Graph.FirstPlans.Frame.Layers.columns,List.length_map]
    have hh := x.D.length.trans (Nat.pow_le_pow_left ((Nat.le_succ _).trans (degree x)) 2)
    exact hh.trans ((Nat.pow_le_pow_right (by have := minimum x; omega)
      (by decide : 2 ≤ 4)).trans (Nat.le_add_right _ 16))
  intro i j b hb
  change (u.M i j).map (GeneratorCoset.project _) = some b at hb
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hb
  change (a.generators.map _).length ≤ _
  rw [List.length_map]
  exact Size.up h₂ ((small i j a ha).trans
    (Nat.pow_le_pow_left ((Nat.le_succ _).trans hs') 2)) (by decide)

def Fits (root : ℕ) : Prop :=
  (Driver.frame u.series).length ≤ root ∧ u.input.length ≤ room x root

theorem fits : u.Fits u.input.length :=
  ⟨u.frame_le,(Nat.le_add_right _ _).trans (Nat.le_add_right _ _)⟩

theorem small_fits {root : ℕ} (h : (Driver.frame u.series).length ≤ root)
    (small : SmallCells x.s u.M) : u.Fits root := by
  refine ⟨h,?_⟩
  rw [input,List.length_append]
  exact (Nat.add_le_add h (u.packet_le small)).trans (Nat.le_add_right _ _)

end Node

end GI.LogSquared.Wide.Wire.RelativeCascade
end
