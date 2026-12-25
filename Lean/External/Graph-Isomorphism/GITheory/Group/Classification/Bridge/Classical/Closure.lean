module

public import GITheory.Group.Classification.Bridge.Classical.Projective

@[expose] public section

/-!
# Matrix equations inside GL

When a faithful representation has image exactly the matrices satisfying
an equation, taking the subgroup closure of the equation in GL recovers
that representation. This allows both submonoid and subtype models.
-/

namespace GI.Simple.ClassicalBridge

open Matrix

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {A T : Type*} [Group A] [Group T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem matrix_center_quotient (p : A →* Matrix I I K) (hp : Function.Injective p)
    (P : Matrix I I K → Prop) (he : ∀ m, m ∈ Set.range p ↔ P m)
    (h : Nonempty (T ≃* projective (Subgroup.closure {g : GL I K | P g.val}))) :
    Nonempty ((A ⧸ Subgroup.center A) ≃* T) := by
  let f : A →* GL I K := p.toHomUnits
  have hi : Function.Injective f := fun _ _ hxy => hp (congrArg Units.val hxy)
  have hr : {g : GL I K | P g.val} = (f.range : Set (GL I K)) := by
    ext g
    change P g.val ↔ ∃ x, f x = g
    rw [← he]
    exact ⟨fun ⟨x,hx⟩ => ⟨x,Units.ext hx⟩,fun ⟨x,hx⟩ => ⟨x,congrArg Units.val hx⟩⟩
  have hc : Subgroup.closure {g : GL I K | P g.val} = f.range := by
    rw [hr,Subgroup.closure_eq]
  exact center_quotient ((MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr hc.symm)) h

end GI.Simple.ClassicalBridge
