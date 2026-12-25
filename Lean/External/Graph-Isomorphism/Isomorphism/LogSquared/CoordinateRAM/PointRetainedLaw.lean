module

public import Isomorphism.LogSquared.CoordinateRAM.PointLawRead

@[expose] public section

/-! # The retained chart keeps the multiplication law across changes of index -/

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

open PointBoard
def outcomeLaw (j : C.activeSlots) : Law :=
  let _ := C.factorEq j
  match ho : outcome C j with
  | none => fun _ _ _ => True
  | some _ => law (outcome_some C j c main ho).readCover.cover.elements.rows

omit [Nontrivial N.V] [DecidableEq P] in
theorem hitLaw {i j : C.activeSlots} (he : j = i)
    {a : Answer (table C j).rows.length} (ho : outcome C j = some a)
    {q w : ℕ} (hp : a.1.val.p = q)
    (hw : a.1.val.m * Nat.clog 2 (a.1.val.p ^ a.1.val.a) = w) :
    let _ := C.factorEq j
    law (cast (congrArg₂ (fun x t => NaturalCover (C.movingType x) t w) he hp)
      (cast (congrArg (NaturalCover (C.movingType j) a.1.val.p) hw)
        (outcome_some C j c main ho).readCover)).cover.elements.rows = outcomeLaw c main i := by
  subst i q w
  unfold outcomeLaw
  split
  · rename_i e
    simp [ho] at e
  · rename_i b e
    have eq := Option.some.inj (ho.symm.trans e)
    subst b
    rfl

set_option maxHeartbeats 500000 in
theorem retained_law (i : C.activeSlots) (hi : keptAt C i c main O)
    (he : O.embed (O.kind i) = i) :
    law (retainedPick c main O i hi he).chart.elements.rows =
      outcomeLaw c main i := by
  cases ho : outcome C (O.embed (O.kind i)) with
  | none =>
    unfold retainedPick
    rw [option_none _ _ ho,on_eq]
    rw [he] at ho
    unfold outcomeLaw
    split
    · exact law_one
    · rename_i h
      simp [ho] at h
  | some a =>
    unfold retainedPick
    rw [option_some _ _ ho,on_eq]
    have hp : a.1.val.p = p := by
      rcases classify C i c main O hi.1 hi.2 with ⟨hz,_⟩ | ⟨b,hb,hb',_⟩
      · simp [ho] at hz
      · exact (Option.some.inj (hb.symm.trans ho)) ▸ hb'
    have hw : weightAt C i O = a.1.val.m * Nat.clog 2 (a.1.val.p ^ a.1.val.a) := by
      unfold weightAt; rw [ho]
    exact hitLaw c main he ho hp hw.symm

theorem whole_law (a : Whole C c main O) :
    law (Row.wholePick c main O a).chart.elements.rows =
      outcomeLaw c main (O.embed (O.kind a.val)) := by
  unfold Row.wholePick
  rw [retained_law]


theorem plain_law (x : R.Blocks c main O)
    (hx : ¬compress C (R.underlying c main O x)) :
    law (localChart R c main O x).elements.rows =
      outcomeLaw c main (O.embed (O.kind (R.underlying c main O x))) := by
  cases x with
  | inl a => exact (hx a.property).elim
  | inr b => exact whole_law c main O b

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
