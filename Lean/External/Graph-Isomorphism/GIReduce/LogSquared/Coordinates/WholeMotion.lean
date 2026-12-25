module

public import GIReduce.LogSquared.Coordinates.NativeSource
public import GIReduce.LogSquared.Coordinates.TransitionIndex

@[expose] public section

/-!
# Transport on the retained copies, with one local group per orbit
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

open GI.Simple
variable [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)

abbrev keptAt : Prop := ¬compress C i ∧ (moving C O c main).rows i = none

theorem kept_stable (g : N.G) :
    keptAt C (C.activePerm g i) c main O ↔ keptAt C i c main O := by
  unfold keptAt
  rw [stable C i g]
  have h := moving_iff C O c main (C.activePerm g i)
  rw [O.kind_stable, ← moving_iff C O c main i] at h
  exact and_congr_right fun _ => by
    cases ha : (moving C O c main).rows (C.activePerm g i) <;>
      cases hb : (moving C O c main).rows i <;> simp [ha,hb] at h ⊢

def keptPerm : N.G →* Equiv.Perm (Whole C c main O) where
  toFun g := (C.activePerm g).subtypePerm (fun x => kept_stable C x c main O g)
  map_one' := Equiv.Perm.ext fun x => Subtype.ext (DFunLike.congr_fun (map_one C.activePerm) x.val)
  map_mul' g h := Equiv.Perm.ext fun x =>
    Subtype.ext (DFunLike.congr_fun (map_mul C.activePerm g h) x.val)

abbrev localKind (x : Whole C c main O) := O.kind x.val
abbrev localGroup (j : O.Rep) := ↥(groupAt C (O.embed j))
abbrev localLimit (j : O.Rep) := restriction C (O.embed j) O

def wholeMotion : Transitions N.G (localKind C c main O) (localGroup C O) where
  π := keptPerm C c main O
  preserves g x := O.kind_stable g x.val
  step j g x hx := (C.movingAut (O.embed j)).rangeRestrict (O.transitions.step j g x.val hx)
  mul j g h x hx := by
    rw [O.transitions.mul,map_mul]
    rfl

abbrev localWeight (j : O.Rep) := weightAt C (O.embed j) O

theorem rep_cost (x : Whole C c main O) :
    (localLimit C O (localKind C c main O x)).index * 2 ^ localWeight C O (localKind C c main O x) ≤
      minIndex (C.movingType x.val) ^ LocalBudget.exponent := by
  have hk := (kept_stable C x.val c main O (O.transport x.val)).mpr x.property
  rw [O.kind_target] at hk
  have h := copy_cost C _ c main O hk.1 hk.2
  rw [minIndex_congr (toRepresentative C x.val O)]
  exact h

end Native
end

end GI.LogSquared.Coordinates

