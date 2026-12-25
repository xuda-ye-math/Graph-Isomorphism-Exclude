module

public import Isomorphism.LogSquared.FrameRAM.MovesInside

@[expose] public section

/-! # Find a minimal invariant subspace in at most the prime dimension many steps -/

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

def Space.shrink : a.Space :=
  if h : u.inside.cut = [] then u else (u.smaller h).pack

theorem Space.shrink_lt (e : u.inside.cut ≠ []) : u.shrink.U < u.U := by
  rw [shrink,dite_eq_right e]
  exact u.smaller_lt e

variable (a : Moves p)
def descend : ℕ → a.Space
  | 0 => a.whole
  | j+1 => (descend j).shrink

theorem dim : finrank (ZMod p) a.V = a.n :=
  (finrank_eq_card_basis a.b).trans (Fintype.card_fin _)

theorem unavoidable (k : ℕ) (h : (a.descend k).U = ⊥) : (⊤ : Submodule (ZMod p) a.V) = ⊥ := by
  induction k with
  | zero => exact h
  | succ j ih =>
    rw [descend,Space.shrink] at h
    split at h
    · exact ih h
    · rename_i he
      exact ((a.descend j).smaller_ne he h).elim

theorem drops (k : ℕ) (h : (a.descend k).inside.cut ≠ []) :
    finrank (ZMod p) (a.descend k).U + k < a.n + 1 := by
  induction k with
  | zero => exact Nat.lt_succ_of_le ((a.descend 0).U.finrank_le.trans a.dim.le)
  | succ j ih =>
    by_cases e : (a.descend j).inside.cut = []
    · rw [descend,Space.shrink,dite_eq_left e] at h
      exact (h e).elim
    have c := Submodule.finrank_lt_finrank_of_lt ((a.descend j).shrink_lt e)
    have w := ih e
    rw [descend]
    omega

abbrev least := a.descend a.n

theorem done : a.least.inside.cut = [] := by
  by_contra h
  have h₀ := a.drops a.n h
  have h₁ := Submodule.finrank_lt_finrank_of_lt (a.least.shrink_lt h)
  unfold least at h₁
  omega
end Moves

end Node

end GI.LogSquared.FrameRAM
end
