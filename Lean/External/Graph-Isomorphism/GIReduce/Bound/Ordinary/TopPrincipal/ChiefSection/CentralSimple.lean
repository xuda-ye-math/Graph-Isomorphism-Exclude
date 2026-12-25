module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.SplitMatrix
public import GITheory.Vector.Affine.Principal.LayerSimple
public import Mathlib.Algebra.Central.End
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Matrix factors in a commuting family

Suppose commuting subalgebras together generate all endomorphisms.
The common kernel of a nilpotent two-sided ideal of one factor contains
a nonzero vector. Every factor preserves that kernel, so every
endomorphism preserves it and the ideal vanishes. Applying this to
the radical gives semisimplicity. The center of a factor commutes
with every generator and consists of scalars. Over a finite field
this identifies the factor with a full endomorphism algebra.
-/

namespace GI.Vector.Coordinates.ChiefSection

open Module

variable {F I X : Type} [Field F] [AddCommGroup X] [Module F X]

private theorem killed_vector [Nontrivial X] (B : Subalgebra F (End F X))
    (J : Ideal B) [J.IsTwoSided] (hn : IsNilpotent J) :
    ∃ x : X, x ≠ 0 ∧ ∀ a ∈ J, a.val x = 0 := by
  obtain ⟨n,hn⟩ := hn
  induction n with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top] at hn
    exact False.elim (top_ne_bot hn)
  | succ n ih =>
    by_cases hz : J ^ n = 0
    · exact ih hz
    obtain ⟨b,hb,hne : b ≠ 0⟩ :=
      IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hz : ⊥ < J ^ n)
    obtain ⟨x,hx⟩ : ∃ x : X, b.val x ≠ 0 := by
      by_contra! h
      exact hne (Subtype.ext (LinearMap.ext h))
    refine ⟨b.val x,hx,fun a ha => ?_⟩
    have hab := Ideal.mul_mem_mul ha hb
    rw [← Ideal.IsTwoSided.pow_succ, hn] at hab
    exact LinearMap.congr_fun (congrArg Subtype.val (show a * b = 0 from hab)) x

variable (A : I → Subalgebra F (End F X))
    (hc : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, Commute a b)
    (hf : (⨆ i, A i) = ⊤)

include hc hf

theorem nilpotent_ideal_eq_bot [Nontrivial X] (i : I) (J : Ideal (A i)) [J.IsTwoSided]
    (hn : IsNilpotent J) : J = ⊥ := by
  let K (x : X) := ∀ a ∈ J, a.val x = 0
  let S : Subalgebra F (End F X) := {
    carrier := {f | ∀ x, K x → K (f x)}
    add_mem' := fun {f g} h t x hx a ha => by
      change a.val (f x + g x) = 0
      rw [map_add,h x hx a ha,t x hx a ha,add_zero]
    mul_mem' := fun {f g} h t x hx => h (g x) (t x hx)
    algebraMap_mem' := fun r x hx a ha => by
      change a.val (r • x) = 0
      rw [map_smul,hx a ha,smul_zero] }
  have hs : ⊤ ≤ S := by
    rw [← hf]
    apply iSup_le
    intro j b hb x hx a ha
    by_cases hij : i = j
    · subst j
      exact hx _ (J.mul_mem_right ⟨b,hb⟩ ha)
    · change (a.val * b) x = 0
      rw [(hc i j hij _ a.property b hb).eq,mul_apply_eq_comp,hx a ha,map_zero]
  obtain ⟨x,hx,hk⟩ := killed_vector (A i) J hn
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one F hx
  refine bot_unique (fun a ha => Subtype.ext (LinearMap.ext fun y => ?_))
  have hm : f.smulRight y ∈ S := hs Algebra.mem_top
  have hy : K (f.smulRight y x) := hm x hk
  rw [LinearMap.smulRight_apply,hf,one_smul] at hy
  exact hy a ha

theorem factor_central (i : I) : Algebra.IsCentral F (A i) where
  out x hx := by
    have he : ⊤ ≤ Subalgebra.centralizer F ({x.val} : Set (End F X)) := by
      rw [← hf]
      refine iSup_le (fun j y hy => (Subalgebra.mem_centralizer_iff F).mpr ?_)
      rintro _ (rfl : _ = x.val)
      by_cases hij : i = j
      · subst j
        exact congrArg Subtype.val ((Subalgebra.mem_center_iff.mp hx ⟨y,hy⟩).symm)
      exact (hc i j hij x.val x.property y hy).eq
    have hz : x.val ∈ Subalgebra.center F (End F X) :=
      Subalgebra.mem_center_iff.mpr fun y =>
        ((Subalgebra.mem_centralizer_iff F).mp (he (show y ∈ (⊤ : Subalgebra F (End F X)) from Algebra.mem_top)) _ rfl).symm
    obtain ⟨c,hc⟩ := Algebra.IsCentral.out hz
    exact ⟨c,Subtype.ext hc⟩

variable [Module.Finite F X] [Nontrivial X]

theorem factor_simple (i : I) : IsSimpleRing (A i) := by
  have : IsArtinianRing (A i) := IsArtinianRing.of_finite F (A i)
  have : IsSemisimpleRing (A i) := IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
    (nilpotent_ideal_eq_bot A hc hf i _ IsSemiprimaryRing.isNilpotent)
  have := factor_central A hc hf i
  apply GI.FiniteAlgebra.LinearRight.simple_of_central_units
  intro x hx hn
  obtain ⟨c,rfl⟩ := (Algebra.IsCentral.mem_center_iff F).mp
    (Subalgebra.mem_center_iff.mpr hx)
  have hn' : c ≠ 0 := fun h => hn (h ▸ map_zero _)
  exact ⟨algebraMap F (A i) c⁻¹,by rw [← map_mul,mul_inv_cancel₀ hn',map_one]⟩

theorem matrix_factor [Finite F] (i : I) :
    ∃ n : ℕ, Nonempty (End F (Fin n → F) ≃ₐ[F] A i) := by
  have := factor_central A hc hf i
  have := factor_simple A hc hf i
  obtain ⟨n,_,_,⟨e⟩⟩ := GI.Vector.Affine.Frame.SlotMatrix.matrix F (A i)
  exact ⟨n,⟨Matrix.toLinAlgEquiv'.symm.trans e.symm⟩⟩

end GI.Vector.Coordinates.ChiefSection
