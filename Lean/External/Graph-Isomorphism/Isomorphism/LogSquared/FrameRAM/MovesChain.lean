module

public import Isomorphism.LogSquared.FrameRAM.MovesMinimal

@[expose] public section

/-! # A composition series with harmless repeated final spaces -/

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
open GI.Service GI.RAM.ShortRead GI.RAM.Auxiliary.SingleExponential
open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
namespace Moves
open BasisRAM GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
variable {p : ℕ} [Fact p.Prime] {a : Moves p} (u : a.Space)

theorem Space.interval (X : Submodule (ZMod p) a.V) (h : a.Keeps X)
    (le : u.U ≤ X) (hi : X ≤ u.next.U) : X = u.U ∨ X = u.next.U := by
  have k : X.map u.U.mkQ ≤ u.up.least.U := (Submodule.map_mono hi).trans u.onto_next.le
  have m := u.up.minimal _ (u.image X h) k
  have lift (Y : Submodule (ZMod p) a.V) (lo : u.U ≤ Y) :
      (Y.map u.U.mkQ).comap u.U.mkQ = Y := by
    rw [Submodule.comap_map_eq,Submodule.ker_mkQ,sup_eq_left.mpr lo]
  rcases m with b|b
  · left
    erw [← lift X le,b,Submodule.comap_bot,Submodule.ker_mkQ]
  right
  erw [← lift X le,← lift u.next.U u.grow,u.onto_next,b]

variable (a : Moves p)
def series : ℕ → a.Space
  | 0 => a.zero
  | j+1 => (series j).next

abbrev term (j : ℕ) := (a.series j).U
theorem nested (j : ℕ) : a.term j ≤ a.term (j+1) := (a.series j).grow
theorem bottom : a.term 0 = ⊥ := rfl
theorem interval (j : ℕ) (X : Submodule (ZMod p) a.V) (h : a.Keeps X)
    (le : a.term j ≤ X) (hi : X ≤ a.term (j+1)) : X = a.term j ∨ X = a.term (j+1) :=
  (a.series j).interval X h le hi

theorem top : a.term a.n = ⊤ := by
  have limit (j : ℕ) (hn : a.term j ≠ ⊤) : j ≤ finrank (ZMod p) (a.term j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have e : a.term j ≠ ⊤ := fun h => hn (top_unique (h.ge.trans (a.nested j)))
      have r : a.term j < a.term (j+1) := lt_of_le_of_ne (a.nested j)
        (fun q => e ((a.series j).full q.symm))
      exact Nat.succ_le_of_lt ((ih e).trans_lt (Submodule.finrank_lt_finrank_of_lt r))
  by_contra hn
  have u := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
  rw [finrank_top,a.dim] at u
  exact (Nat.not_lt_of_le (limit _ hn)) u
end Moves

end Node

end GI.LogSquared.FrameRAM
end
