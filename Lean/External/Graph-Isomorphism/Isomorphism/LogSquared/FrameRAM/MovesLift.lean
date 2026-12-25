module

public import Isomorphism.LogSquared.FrameRAM.MovesPreimage
public import Isomorphism.LogSquared.FrameRAM.MovesInherited
public import Isomorphism.LogSquared.FrameRAM.MovesBounds

@[expose] public section

/-! # Pull back a displayed invariant subspace through a quotient -/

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

namespace Space
variable (r : u.up.Space)
def lift : a.Space where
  U := r.U.comap u.U.mkQ
  kept := u.preimage r.U r.kept
  rows := Fiber.rows (BasisRAM.axes a.b) (BasisRAM.axes u.up.b) u.U.mkQ r.rows
  spans := by erw [Fiber.span,r.spans]; rfl

theorem covers : u.U ≤ (u.lift r).U := by
  intro x hx
  change u.U.mkQ x ∈ r.U
  rw [show u.U.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx]
  exact r.U.zero_mem

theorem onto : (u.lift r).U.map u.U.mkQ = r.U :=
  Submodule.map_comap_eq_of_surjective u.U.mkQ_surjective _

end Space
open BasisRAM GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {a : ∀ i, Moves (p i)}
variable {u : ∀ i, (a i).Space} (h : Display Γ u)
include h

theorem Display.lift {r : ∀ i, (u i).up.Space} (k : Display Γ (a := fun i => (u i).up) r) :
    Display Γ (a := a) (fun i => (u i).lift (r i)) :=
  ⟨h.toRead,h.projection.fiber _ k.rows⟩
end Moves

end Node

end GI.LogSquared.FrameRAM
end
