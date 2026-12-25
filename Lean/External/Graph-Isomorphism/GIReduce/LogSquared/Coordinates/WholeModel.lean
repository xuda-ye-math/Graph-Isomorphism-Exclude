module

public import GIReduce.LogSquared.Coordinates.WholeMotion
public import GITheory.LogSquared.Models.NaturalCover

@[expose] public section

/-!
# Matrix realizations and individual weights of retained orbit types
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


def RealizationAt : Prop :=
  (weightAt C i O = 1 ∧ restriction C i O = ⊥) ∨
    (restriction C i O = LocalBudget.inners _ (C.movingAut_full i) ∧
      Nonempty (NaturalCover (C.movingType i) p (weightAt C i O)))

theorem model_at (hi : keptAt C i c main O) (he : O.embed (O.kind i) = i) :
    RealizationAt C i O ∧ 2 ^ weightAt C i O ≤ (d+2)^32 := by
  have hr := classify C i c main O hi.1 hi.2
  unfold RealizationAt restriction weightAt
  rcases hr with ⟨hs,_⟩ | ⟨a,hs,hp,_,_,hv⟩
  · rw [hs]
    exact ⟨.inl ⟨rfl,rfl⟩,(Nat.pow_le_pow_left (by omega : 2 ≤ d+2) 1).trans
      (Nat.pow_le_pow_right (by omega) (by decide))⟩
  · rw [hs]
    let _ := C.factorEq (O.embed (O.kind i))
    have hn := hv.natural
    have hn' : Nonempty (NaturalCover (C.movingType i) p
        (a.1.val.m * Nat.clog 2 (a.1.val.p ^ a.1.val.a))) := by
      let w := a.1.val.m * Nat.clog 2 (a.1.val.p ^ a.1.val.a)
      exact (congrArg₂ (fun j r => Nonempty (NaturalCover (C.movingType j) r w)) he hp).mp hn
    have ht := vector_size C _ c main hs
    have hq : 1 < a.1.val.p ^ a.1.val.a :=
      one_lt_pow₀ a.1.fits.2.1.one_lt (Nat.ne_of_gt a.1.fits.2.2.1)
    exact ⟨.inr ⟨rfl,hn'⟩,(LocalBudget.vector hq ht).trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem local_model (x : Whole C c main O) :
    RealizationAt C (O.embed (localKind C c main O x)) O ∧
      2^localWeight C O (localKind C c main O x) ≤ (d+2)^32 := by
  have hk := (kept_stable C x.val c main O (O.transport x.val)).mpr x.property
  rw [O.kind_target] at hk
  exact model_at C _ c main O hk (congrArg O.embed (O.kind_embed _))

end Native
end

end GI.LogSquared.Coordinates

