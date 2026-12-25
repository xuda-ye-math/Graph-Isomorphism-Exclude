module

public import Isomorphism.LogSquared.FrameRAM.MovesDisplay

@[expose] public section

/-! # Bound all intermediate spaces by a row reduction -/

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

abbrev Space.pack : a.Space where
  U := u.U
  kept := u.kept
  rows := echelon u.rows (BasisRAM.axes a.b).tests
  spans := (echelon_correct _ _ (fun v _ => (BasisRAM.axes a.b).separates v)).1.trans u.spans

theorem Space.packed : u.pack.rows.length ≤ a.n := by
  have e := echelon_length u.rows (BasisRAM.axes a.b).tests
  simpa only [BasisRAM.axes,Coordinates.fromBasis,List.length_map,List.length_finRange] using e

theorem Space.room (h : u.rows.length ≤ a.n) :
    (BasisRAM.matrix a.b u.rows).length ≤
      Elimination.capacity p a.n (BasisRAM.axes a.b).tests.length :=
  (Elimination.rows_length _ _).trans
    (Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul_right _ h))

open BasisRAM GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {a : ∀ i, Moves (p i)}
variable {u : ∀ i, (a i).Space} (h : Display Γ u)
include h

theorem Display.pack : Display Γ (a := a) (fun i => (u i).pack) :=
  ⟨h.toRead,Elimination.echelon _ _ h.base.prime h.base.width h.rows⟩
end Moves

end Node

end GI.LogSquared.FrameRAM
end
