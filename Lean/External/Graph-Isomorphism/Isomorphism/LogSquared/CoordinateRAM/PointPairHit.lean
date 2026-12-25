module

public import Isomorphism.LogSquared.CoordinateRAM.PointPairSelected
public import Isomorphism.LogSquared.CoordinateRAM.PointFiber

@[expose] public section

/-! # Transport the zero pairing through the retained natural cover -/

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

def chartPair {T : Type} [Group T] {w : ℕ} (L : LinearChart T w) :=
  ModelPlay.zeroAt L.vectors.rows

omit [Nontrivial N.V] [DecidableEq P] in
theorem hitPair {i j : C.activeSlots} (he : j = i)
    {a : Answer (table C j).rows.length} (ho : outcome C j = some a)
    {q w : ℕ} (hp : a.1.val.p = q)
    (hw : a.1.val.m * Nat.clog 2 (a.1.val.p ^ a.1.val.a) = w) :
    let _ := C.factorEq j
    MatchPlay.coverPair (cast (congrArg₂ (fun x t => NaturalCover (C.movingType x) t w) he hp)
      (cast (congrArg (NaturalCover (C.movingType j) a.1.val.p) hw)
        (outcome_some C j c main ho).readCover)) =
      MatchPlay.trialPair a.1 a.2 := by
  subst i q w
  let _ := C.factorEq j
  exact MatchPlay.cover_pair (outcome_some C j c main ho)

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
