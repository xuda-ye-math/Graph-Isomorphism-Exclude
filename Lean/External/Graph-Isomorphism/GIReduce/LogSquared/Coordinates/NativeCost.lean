module

public import GIReduce.LogSquared.Coordinates.LocalBudget

@[expose] public section

/-!
# The actual stabilizer image and weight of each retained copy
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

abbrev groupAt := (C.movingAut i).range

def restriction : Subgroup (groupAt C i) :=
  match outcome C (O.embed (O.kind i)) with
  | none => ⊥
  | some _ => LocalBudget.inners _ (C.movingAut_full i)

def weightAt : ℕ :=
  match outcome C (O.embed (O.kind i)) with
  | none => 1
  | some a => a.1.val.m * Nat.clog 2 (a.1.val.p ^ a.1.val.a)

theorem copy_cost (hi : ¬compress C i) (hr : (moving C O c main).rows i = none) :
    (restriction C i O).index * 2^weightAt C i O ≤
      minIndex (C.movingType i) ^ LocalBudget.exponent := by
  unfold restriction weightAt
  rcases classify C i c main O hi hr with ⟨he,h⟩ | ⟨a,he,hp,hv,_⟩
  · rw [he]
    exact LocalBudget.cheap (groupAt C i) main.factors h
  · rw [he]
    have hq : 1 < a.1.val.p ^ a.1.val.a :=
      one_lt_pow₀ a.1.fits.2.1.one_lt (Nat.ne_of_gt a.1.fits.2.2.1)
    exact LocalBudget.defining _ main.factors (C.movingAut_full i) (m := a.1.val.m) hq
      (by rw [hp]; exact hv)

end Native
end

end GI.LogSquared.Coordinates

