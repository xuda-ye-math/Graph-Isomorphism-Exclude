module

public import GITheory.Vector.Affine.Principal.Annihilator

@[expose] public section

/-!
# The residual action on an endomorphism-field line

Each element fixing the annihilator acts on its entire line by a
commutant operator. Thus the restriction has an abelian image even
if its permutation cover is nonsolvable.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

variable {n : ℕ} (b : Basis (Fin n) F ρ.operators)
  (v : V) (S : Subgroup G)
  (h : ∀ g ∈ S, ρ.act g v ∈ ρ.line b v)

theorem commute_at (T : ρ.commutant b) (g : G) (z : V) :
    ρ.act g (T.val z) = T.val (ρ.act g z) :=
  DFunLike.congr_fun (ρ.commutant_commutes b T ⟨_,ρ.act_mem g⟩) z

include h in
theorem acts_line (g : S) (z : V) (hz : z ∈ ρ.line b v) :
    ρ.act g.val z ∈ ρ.line b v := by
  obtain ⟨T,rfl⟩ := LinearMap.mem_range.mp hz
  obtain ⟨U,hu⟩ := LinearMap.mem_range.mp (h g.val g.property)
  refine ⟨T*U,?_⟩
  change T.val (U.val v) = ρ.act g.val (T.val v)
  rw [ρ.commute_at b]
  exact congrArg T.val hu

noncomputable def onLine : LinearRight F S (ρ.line b v) where
  act g := (ρ.act g.val).restrict (ρ.acts_line b v S h g)
  act_one z := Subtype.ext (ρ.act_one z.val)
  act_mul g k z := Subtype.ext (ρ.act_mul g.val k.val z.val)

include h in
theorem acts_as_scalar (hc : IsField (ρ.commutant b)) (g : S) :
    ∃ T : ρ.commutant b, ∀ z : ρ.line b v, ρ.act g.val z.val = T.val z.val := by
  obtain ⟨T,ht⟩ := LinearMap.mem_range.mp (h g.val g.property)
  refine ⟨T,fun z => ?_⟩
  obtain ⟨U,hu⟩ := LinearMap.mem_range.mp z.property
  change U.val v = z.val at hu
  change T.val v = ρ.act g.val v at ht
  rw [← hu,ρ.commute_at b,← ht]
  exact congrArg (fun a : ρ.commutant b => a.val v) (hc.mul_comm U T)

theorem onLine_solvable (hc : IsField (ρ.commutant b)) :
    Group.IsSolvable (ρ.onLine b v S h).left.range := by
  apply Group.isSolvable_of_comm
  rintro ⟨_,g,rfl⟩ ⟨_,k,rfl⟩
  obtain ⟨T,ht⟩ := ρ.acts_as_scalar b v S h hc g⁻¹
  apply Subtype.ext
  apply LinearEquiv.ext
  intro z
  apply Subtype.ext
  change ρ.act (g⁻¹ : S).val (ρ.act (k⁻¹ : S).val z.val) =
    ρ.act (k⁻¹ : S).val (ρ.act (g⁻¹ : S).val z.val)
  rw [ht z,ρ.commute_at b]
  exact ht ((ρ.onLine b v S h).act k⁻¹ z)

end GI.FiniteAlgebra.LinearRight
