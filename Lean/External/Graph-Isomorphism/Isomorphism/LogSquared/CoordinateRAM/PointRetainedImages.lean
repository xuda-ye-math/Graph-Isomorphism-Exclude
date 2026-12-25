module

public import Isomorphism.LogSquared.CoordinateRAM.PointPending

@[expose] public section

/-! # Projected covering rows in the original order of the active factor -/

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


def images {T : Type} [Group T] {q w : ℕ} (D : NaturalCover T q w) : List T :=
  D.cover.elements.rows.map D.cover.project

def factorRows (j : C.activeSlots) : List (C.movingType j) :=
  let _ := C.factorEq j
  match ho : outcome C j with
  | none => [1]
  | some _ => images (outcome_some C j c main ho).readCover

omit [Nontrivial N.V] [DecidableEq P] in
theorem hitRows {i j : C.activeSlots} (he : j = i)
    {a : Answer (table C j).rows.length} (ho : outcome C j = some a)
    {q w : ℕ} (hp : a.1.val.p = q)
    (hw : a.1.val.m * Nat.clog 2 (a.1.val.p ^ a.1.val.a) = w) :
    let _ := C.factorEq j
    images (cast (congrArg₂ (fun x t => NaturalCover (C.movingType x) t w) he hp)
      (cast (congrArg (NaturalCover (C.movingType j) a.1.val.p) hw)
        (outcome_some C j c main ho).readCover)) = factorRows c main i := by
  subst i q w
  unfold factorRows
  split
  · rename_i e
    simp [ho] at e
  · rename_i b e
    have eq := Option.some.inj (ho.symm.trans e)
    subst b
    rfl

abbrev forgetLocal (i : C.activeSlots) :=
  (groupAt C i).subtype.comp (Native.restriction C i O).subtype

abbrev placed (i : C.activeSlots) (hi : keptAt C i c main O)
    (he : O.embed (O.kind i) = i) :=
  let B := (retainedPick c main O i hi he).chart
  (B.elements.rows.map B.project).map (forgetLocal O i)

set_option maxHeartbeats 500000 in
theorem placed_eq (i : C.activeSlots) (hi : keptAt C i c main O)
    (he : O.embed (O.kind i) = i) :
    placed c main O i hi he = (factorRows c main i).map MulAut.conj := by
  cases ho : outcome C (O.embed (O.kind i)) with
  | none =>
    unfold placed retainedPick
    rw [option_none _ _ ho,on_eq]
    rw [he] at ho
    unfold factorRows
    split
    · change [1] = [MulAut.conj (1 : C.movingType i)]
      rw [map_one]
    · rename_i h
      simp [ho] at h
  | some a =>
    unfold placed retainedPick
    rw [option_some _ _ ho,on_eq]
    have hp : a.1.val.p = p := by
      rcases classify C i c main O hi.1 hi.2 with ⟨hz,_⟩ | ⟨b,hb,hb',_⟩
      · simp [ho] at hz
      · exact (Option.some.inj (hb.symm.trans ho)) ▸ hb'
    have hw : weightAt C i O = a.1.val.m * Nat.clog 2 (a.1.val.p ^ a.1.val.a) := by
      unfold weightAt; rw [ho]
    rw [← hitRows c main he ho hp hw.symm]
    dsimp only [LinearChart.rename,LinearChart.natural]
    simp only [images,List.map_map]
    rfl

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
