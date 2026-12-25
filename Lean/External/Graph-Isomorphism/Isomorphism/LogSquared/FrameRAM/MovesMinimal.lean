module

public import Isomorphism.LogSquared.FrameRAM.MovesShrink
public import Isomorphism.LogSquared.FrameRAM.MovesLift

@[expose] public section

/-! # There is no invariant intermediate subspace in the final step -/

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
variable {p : ℕ} [Fact p.Prime] (a : Moves p)

theorem minimal (X : Submodule (ZMod p) a.V) (hx : a.Keeps X) (le : X ≤ a.least.U) :
    X = ⊥ ∨ X = a.least.U := by
  let Y : Submodule (ZMod p) a.least.inside.V := X.comap a.least.U.subtype
  have e : Y.map a.least.U.subtype = X := by
    rw [show Y = X.comap a.least.U.subtype from rfl,Submodule.map_comap_eq,
      Submodule.range_subtype,inf_eq_right.mpr le]
  have hy := (a.least.inherited Y).mp (by rw [e];exact hx)
  rcases a.least.inside.stop a.done Y hy with k|k
  · exact .inl (e.symm.trans (by erw [k,Submodule.map_bot]))
  · exact .inr (e.symm.trans (by erw [k,Submodule.map_top,Submodule.range_subtype]))

variable {a : Moves p} (u : a.Space)
abbrev Space.next := (u.lift u.up.least).pack

theorem Space.grow : u.U ≤ u.next.U := u.covers _
theorem Space.onto_next : u.next.U.map u.U.mkQ = u.up.least.U := u.onto _

theorem Space.full (h : u.next.U = u.U) : u.U = ⊤ := by
  have z : u.up.least.U = ⊥ := by
    rw [← u.onto_next,h]
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero u.U).mpr hx
  have w := u.up.unavoidable _ z
  apply top_unique
  intro x _
  exact (Submodule.Quotient.mk_eq_zero u.U).mp
    (show u.U.mkQ x ∈ (⊥ : Submodule (ZMod p) u.up.V) from w.le (Submodule.mem_top))
end Moves

end Node

end GI.LogSquared.FrameRAM
end
