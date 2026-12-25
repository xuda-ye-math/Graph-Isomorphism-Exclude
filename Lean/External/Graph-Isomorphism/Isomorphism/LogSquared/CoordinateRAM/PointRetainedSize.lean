module

public import Isomorphism.LogSquared.CoordinateRAM.PointLocalSizes

@[expose] public section

/-! # Count the listed lifts without changing the cost index or the moving slot -/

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


theorem castWeight {T : Type} [Group T] {q w r : ℕ} (e : w = r)
    (D : NaturalCover T q w) :
    (cast (congrArg (NaturalCover T q) e) D).cover.elements.rows.length =
      D.cover.elements.rows.length := by subst r; rfl

omit [Nontrivial N.V] [DecidableEq P] in
theorem castSlot {i j : C.activeSlots} {q t w : ℕ} (he : j = i) (hp : q = t)
    (D : NaturalCover (C.movingType j) q w) :
    (cast (congrArg₂ (fun x u => NaturalCover (C.movingType x) u w) he hp)
      D).cover.elements.rows.length = D.cover.elements.rows.length := by
  subst i t
  rfl

def outcomeLength (j : C.activeSlots) : ℕ :=
  let _ := C.factorEq j
  match ho : outcome C j with
  | none => 1
  | some _ => (outcome_some C j c main ho).readCover.cover.elements.rows.length

theorem option_none {X : Type} {Y : Type 1} {o : Option X} (f : o = none → Y)
    (g : ∀ a, o = some a → Y) (e : o = none) :
    Option.casesOn (motive := fun t => o = t → Y) o f g rfl = f e := by
  subst o
  rfl

theorem option_some {X : Type} {Y : Type 1} {o : Option X} (f : o = none → Y)
    (g : ∀ a, o = some a → Y) {a : X} (e : o = some a) :
    Option.casesOn (motive := fun t => o = t → Y) o f g rfl = g a e := by
  subst o
  rfl

theorem on_eq {X : Type} {Y : Type 1} {o z : X} (f : o = z → Y) (h : z = o) :
    Eq.ndrec (motive := fun t => o = t → Y) f h rfl = f h.symm := by
  subst z
  rfl

set_option maxHeartbeats 500000 in
theorem retained_length (i : C.activeSlots) (hi : keptAt C i c main O)
    (he : O.embed (O.kind i) = i) :
    (retainedPick c main O i hi he).chart.elements.rows.length =
      outcomeLength c main (O.embed (O.kind i)) := by
  unfold retainedPick outcomeLength
  split <;> rename_i ho
  · rw [option_none _ _ ho,on_eq]
    rfl
  · rw [option_some _ _ ho,on_eq]
    dsimp only [LinearChart.rename, LinearChart.natural]
    rw [castSlot he, castWeight]
    · unfold weightAt; rw [ho]
    · rcases classify C i c main O hi.1 hi.2 with ⟨hz,_⟩ | ⟨b,hb,hb',_⟩
      · simp [ho] at hz
      · exact (Option.some.inj (hb.symm.trans ho)) ▸ hb'

theorem whole_length (a : Whole C c main O) :
    (Row.wholePick c main O a).chart.elements.rows.length =
      outcomeLength c main (O.embed (O.kind a.val)) := by
  unfold Row.wholePick
  rw [retained_length, O.kind_embed]

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
