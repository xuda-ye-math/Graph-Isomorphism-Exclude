module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Isolate

@[expose] public section

/-!
# The kernel of one coordinate detects the corresponding matrix factor

Perfectness removes the scalar ambiguity in commuting with the
lifts supported on the selected coordinate. Conversely every other
single-coordinate lift belongs to the projection kernel.
-/

noncomputable section

namespace GI.Vector.Coordinates.ChiefSection.Power

open Module GI.FiniteAlgebra

variable {F I T X : Type} [Field F] [DecidableEq I] [Finite I] [Group T] [Group.IsPerfect T]
    [AddCommGroup X] [Module F X] (τ : ProjectiveRight F (I → T) X)
    (i : I) (z : End F X)

omit [Finite I] in
theorem complement_commutes (hz : z ∈ component τ i) (t : I → T) (ht : t i = 1) :
    Commute z (τ.act t).toLinearMap := by
  apply Commute.symm
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hz
  rintro _ ⟨u,rfl⟩
  let L := τ.act t
  have ha (v : T) : ∃ c : Fˣ, L.conj ((coordinate τ i).act v).toLinearMap =
      (c : F) • ((coordinate τ i).act v).toLinearMap := by
    have e : Pi.mulSingle i v * t = t * Pi.mulSingle i v := by
      funext j
      by_cases h : j = i
      · subst j
        rw [Pi.mul_apply,Pi.mul_apply,ht,mul_one,one_mul]
      rw [Pi.mul_apply,Pi.mul_apply,Pi.mulSingle_eq_of_ne h,mul_one,one_mul]
    have h := conjugate_lift τ t (Pi.mulSingle i v)
    rw [mul_assoc,e,inv_mul_cancel_left] at h
    exact h
  have he := Normalized.fixes_lifts (coordinate τ i) L ha u
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun he (L x)
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply] at hx
  exact hx

theorem component_iff (B : MatrixFactor τ i)
    (full : Submodule.span F (Set.range fun t => (τ.act t).toLinearMap) = ⊤) :
    z ∈ B.sub.range ↔ ∀ t, t i = 1 → Commute z (τ.act t).toLinearMap := by
  rw [B.range]
  refine ⟨complement_commutes τ i z,fun hz => ?_⟩
  let f := B.sub.comp Matrix.toLinAlgEquiv'.toAlgHom
  have h : f.range = component τ i := by
    rw [← B.range]
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      exact ⟨_,rfl⟩
    · rintro _ ⟨a,rfl⟩
      obtain ⟨x,rfl⟩ := Matrix.toLinAlgEquiv'.surjective a
      exact ⟨_,rfl⟩
  apply Slice.isolate f (component τ) i (commute τ) (generates τ full) h z
  intro j hne b hb
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb
  rintro _ ⟨u,rfl⟩
  exact hz (Pi.mulSingle j u) (Pi.mulSingle_eq_of_ne hne _)

end GI.Vector.Coordinates.ChiefSection.Power

