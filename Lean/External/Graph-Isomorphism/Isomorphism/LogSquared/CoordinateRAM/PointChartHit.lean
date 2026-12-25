module

public import Isomorphism.LogSquared.CoordinateRAM.PointChartSelected

@[expose] public section

/-! # The indexed action test survives the casts in a retained natural chart -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models

namespace RowPoints
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief} [Nontrivial N.V] [DecidableEq P]
    (R : Row C) (c : CoverFacts) (main : GI.CFSG) (O : SlotOrbit C.activePerm)

open scoped _root_.Classical

def chartActions {T : Type} [Group T] {w : ℕ} (L : LinearChart T w) :=
  ModelPlay.indexed L.elements.rows (fun g => (L.matrix g).val) L.vectors.rows

omit [Nontrivial N.V] [DecidableEq P] in
theorem hitActions {i j : C.activeSlots} (he : j = i)
    {a : Answer (table C j).rows.length} (ho : outcome C j = some a)
    {q w : ℕ} (hp : a.1.val.p = q)
    (hw : a.1.val.m * Nat.clog 2 (a.1.val.p ^ a.1.val.a) = w) :
    let _ := C.factorEq j
    MatchPlay.coverOps (cast (congrArg₂ (fun x t => NaturalCover (C.movingType x) t w) he hp)
      (cast (congrArg (NaturalCover (C.movingType j) a.1.val.p) hw)
        (outcome_some C j c main ho).readCover)) =
      MatchPlay.trialOps a.1 a.2 := by
  subst i q w
  let _ := C.factorEq j
  exact MatchPlay.cover_ops (outcome_some C j c main ho)

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
