module

public import GITheory.LogSquared.Positions.DefectPair
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.GroupTheory.Index

@[expose] public section

/-!
# Bounding both the number and the orders of discrepancy characters
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module
namespace Discrepancy
variable {F V D K : Type} [Field F] [AddCommGroup V] [Module F V] [Group D] [Group K]
    (A : ProjectiveRight F D V) (B : ProjectiveRight F K V)

variable [Finite K]

theorem index [Finite D] (f : D →* (K →* Fˣ)) : f.ker.index ≤ Nat.card K := by
  classical
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  let _ := Fintype.ofFinite f.range
  let _ := Fintype.ofFinite K
  let t (g : f.range) := (Units.coeHom F).comp g.val
  have hi : Function.Injective t :=
    fun _ _ he => Subtype.ext (MonoidHom.ext fun x => Units.ext (DFunLike.congr_fun he x))
  have h := ((linearIndependent_monoidHom K F).comp t hi).fintype_card_le_finrank
  rw [finrank_pi] at h
  rwa [Subgroup.index_ker,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]

theorem kill (χ : K →* Fˣ) : ∃ k : K, ∀ n : ℕ, k^n = 1 → χ^n = 1 := by
  have : Finite χ.range := Finite.of_surjective _ χ.rangeRestrict_surjective
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := χ.range)
  obtain ⟨k,rfl⟩ := χ.rangeRestrict_surjective g
  refine ⟨k,fun n hn => MonoidHom.ext fun l => ?_⟩
  obtain ⟨m,hm⟩ := (Submonoid.mem_powers_iff _ _).mp (hg (χ.rangeRestrict l))
  have he : χ k ^ m = χ l := congrArg Subtype.val hm
  rw [MonoidHom.pow_apply,MonoidHom.one_apply,← he,← pow_mul,Nat.mul_comm,pow_mul,
    ← map_pow,hn,map_one,one_pow]

variable {A B} (P : Pair A B)

theorem Pair.power (d : D) : ∃ k : K, ∀ n : ℕ, k^n = 1 → d^n ∈ P.hom.ker := by
  obtain ⟨k,hk⟩ := kill (P.hom d)
  exact ⟨k,fun n hn => MonoidHom.mem_ker.mpr ((map_pow P.hom d n).trans (hk n hn))⟩

end Discrepancy
end GI.LogSquared.Positions
end

