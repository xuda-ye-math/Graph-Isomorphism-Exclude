module

public import Isomorphism.LogSquared.CoordinateRAM.PointVectorCount

@[expose] public section

/-! # Recover the vector count from a retained model across the two casts -/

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



theorem ready_count {T : Type} [Group T] [DecidableEq T] {l : List T} {h : ∀ y, y ∈ l}
    {b : Answer l.length} (z : Ready h b) :
    z.readCover.vectors.rows.length = (b.1.val.p ^ b.1.val.a) ^ b.1.val.m := by
  rw [z.readCover.vectors.length,Nat.card_fun,z.readCover.cover.dimension]
  let _ : Fact b.1.val.p.Prime := ⟨b.1.fits.2.1⟩
  let _ : NeZero b.1.val.a := ⟨Nat.ne_of_gt b.1.fits.2.2.1⟩
  exact congrArg (fun t => t ^ b.1.val.m) (PowerCode.size b.1.val.p b.1.val.a)

omit [Nontrivial N.V] [DecidableEq P] in
theorem hitVectors {i j : C.activeSlots} (he : j = i)
    {a : Answer (table C j).rows.length} (ho : outcome C j = some a)
    {q w : ℕ} (hp : a.1.val.p = q)
    (hw : a.1.val.m * Nat.clog 2 (a.1.val.p ^ a.1.val.a) = w) :
    let _ := C.factorEq j
    (cast (congrArg₂ (fun x t => NaturalCover (C.movingType x) t w) he hp)
      (cast (congrArg (NaturalCover (C.movingType j) a.1.val.p) hw)
        (outcome_some C j c main ho).readCover)).vectors.rows.length =
        (a.1.val.p ^ a.1.val.a) ^ a.1.val.m := by
  subst i q w
  let _ := C.factorEq j
  exact ready_count (outcome_some C j c main ho)

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
