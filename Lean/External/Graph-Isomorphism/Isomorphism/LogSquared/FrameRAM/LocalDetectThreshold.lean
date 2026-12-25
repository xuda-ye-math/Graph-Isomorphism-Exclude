module

public import Isomorphism.LogSquared.FrameRAM.LocalDetectHull
public import Isomorphism.LogSquared.FrameRAM.MarkComparison

@[expose] public section

/-! # The exact section threshold and large-order comparison with bounded integers -/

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
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
open GI.LogSquared.Wide.Wire GI.Service
variable {g h : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}
open DualAxis.Detect

theorem section_num {r : α → ℕ} (n : Num Γ r) :
    Num Γ (fun i => sectionBits (r i)) := by
  let m := fun i => r i ^ 7 + 1
  have v := Cap.fixed_power n 7
  have b : ∀ i, sectionBits (r i) < m i :=
    fun i => Nat.lt_succ_of_le (Nat.find_min' _ (Nat.le_self_pow (by decide) _))
  exact firstFin (p := fun i j => r i ^ 7 ≤ j.val ^ 4) (v.add (Num.const Γ 1))
    (Marks.atMost (v.liftFin m) (Cap.fixed_power (Num.finIndex Γ m) 4))
    (fun i => ⟨_,b i⟩) (fun i => Nat.find_spec (seventh_exists (r i)))
    (fun i _ h => Nat.find_min (seventh_exists (r i)) h)

theorem power_smaller {b n : α → ℕ} (w : Num Γ b) (z : Num Γ n) :
    Num Γ (fun i => bit (2^b i < n i)) :=
  (Marks.below w (logarithm z (Num.const Γ 2) (fun _ => by decide))).congr
    fun _ => congrArg bit (propext (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)))
end Local

end Node

end GI.LogSquared.FrameRAM
end
