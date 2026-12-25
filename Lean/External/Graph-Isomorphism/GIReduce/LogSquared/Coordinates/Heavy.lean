module

public import GIReduce.LogSquared.Coordinates.WholeModel
public import GIReduce.LogSquared.Coordinates.PositionCount
public import GIReduce.LogSquared.Coordinates.PositionBudget

@[expose] public section

/-!
# Every heavy position has a listed cover in the working characteristic
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

variable (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)


theorem individual (x : R.Positions c main O) :
    R.weight c main O x ≤ Cutoff.width d N.action.weight := by
  by_cases h : Cutoff.threshold N.action.weight ≤ R.weight c main O x
  · obtain ⟨i,rfl⟩ := R.heavy c main O h
    apply le_trans _ (le_max_right _ _)
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [mul_comm 32,pow_mul]
    exact (local_model C c main O i).2.trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  exact (Nat.le_of_not_ge h).trans (le_max_left _ _)

def HeavyCover (x : R.Positions c main O) : Prop :=
  ∃ i : Whole C c main O, x = Sum.inl (Sum.inr i) ∧
    let j := localKind C c main O i
    let T := C.movingType (O.embed j)
    ∃ D : NaturalCover T p (R.weight c main O x),
      D.cover.elements.rows.length ≤ Nat.card T ^ 64 ∧
      ∃ e : T ≃* localLimit C O j,
        ∀ t : T, (e t).val.val = MulAut.conj t

theorem heavy_cover {x : R.Positions c main O}
    (h : Cutoff.threshold N.action.weight ≤ R.weight c main O x) :
    R.HeavyCover c main O x := by
  obtain ⟨i,rfl⟩ := R.heavy c main O h
  let j := localKind C c main O i
  let y := O.embed j
  change Cutoff.threshold N.action.weight ≤ weightAt C y O at h
  rcases (local_model C c main O i).1 with ⟨hw,_⟩|⟨hl,⟨D⟩⟩
  · exact (not_lt.mpr (h.trans hw.le) (one_light _)).elim
  refine ⟨i,rfl,D,D.length,?_⟩
  let f := toInner (MonoidHom.id (C.movingType y)) (C.movingAut_full y)
  have hf : Function.Injective f := fun _ _ he =>
    GI.Simple.conj_injective (congrArg Subtype.val he)
  let e : C.movingType y ≃* localLimit C O j :=
    (MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hl.symm)
  exact ⟨e,fun _ => rfl⟩

end Row

end Native
end

end GI.LogSquared.Coordinates

