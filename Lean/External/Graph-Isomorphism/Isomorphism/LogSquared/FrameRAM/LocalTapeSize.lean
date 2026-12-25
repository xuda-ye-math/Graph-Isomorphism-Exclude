module

public import Isomorphism.LogSquared.FrameRAM.LocalTapeStore

@[expose] public section

/-! # A single polynomial space envelope for every flag state -/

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
variable {t : ∀ i, Flag.Index (a i).F (a i).V} {f : ∀ i, (a i).DualList}
open GI.LogSquared.Classical.Twist.Data (tuples tuples_size)
open GI.LogSquared.Wide.Wire
variable {p : α → ℕ} {s : ∀ i, Flag.Track (ρ i) (p i)}
open GI.RAM.Auxiliary.SingleExponential.Double
namespace Tape

def room (b : Space) := (2+b.degree+b.order)^10

theorem fits {b : Space} {k : b.Motion} {q : ℕ} (y : Flag.Track k q) :
    (word (b := b) y).length ≤ room b := by
  let N := 2+b.degree+b.order
  have h : 2 ≤ N := by unfold N; omega
  have m : b.degree ≤ N^1 := by rw [pow_one]; unfold N; omega
  have n : b.order ≤ N^1 := by rw [pow_one]; unfold N; omega
  have u : (mask (b := b) y.A).length ≤ N^5 := by
    apply length _ _ (k := 1) h m
    intro x
    rw [ones_length,pow_one]
    unfold bit
    split <;> omega
  have v : (moves (b := b) y.act).length ≤ N^9 := by
    apply length _ _ (k := 5) h n
    intro g
    apply length _ _ (k := 1) h m
    intro x
    rw [ones_length]
    exact (Roster.position b.vectors (y.act g x)).isLt.le.trans m
  exact Size.joined h u v

theorem roomNum (d : Read Γ a) : Num Γ (fun i => room (a i)) :=
  Cap.fixed_power (((Num.const Γ 2).add d.degree).add d.order) 10

end Tape
end Local

end Node

end GI.LogSquared.FrameRAM
end
