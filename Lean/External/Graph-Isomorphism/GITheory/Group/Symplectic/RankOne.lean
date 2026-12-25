module

public import GITheory.Group.Symplectic.Projective

@[expose] public section

/-!
# The rank-one overlap

When the extension and base fields coincide, restriction is onto.
This gives the standard isomorphisms with SL₂ and PSL₂ respectively.
-/

namespace GI.Symplectic

open Matrix
open scoped MatrixGroups
variable (F : Type*) [Field F]

theorem onto : Function.Surjective (includeSL (LinearMap.id : F →ₗ[F] F)) := by
  intro g
  let a := g.val (1,0)
  let b := g.val (0,1)
  have h : a.1 * b.2 - b.1 * a.2 = 1 := by
    have hy := preserve g (0,1) (1,0)
    change b.2 * a.1 - b.1 * a.2 = 1 * 1 - 0 * 0 at hy
    rwa [mul_comm b.2,one_mul,zero_mul,sub_zero] at hy
  let M : SL(2,F) := ⟨!![a.1,b.1;a.2,b.2], by simpa [det_fin_two] using h⟩
  refine ⟨M,?_⟩
  apply ext
  rintro ⟨x,y⟩
  have he : g.val (x,y) = x • a + y • b := by
    change g.val (x,y) = x • g.val (1,0) + y • g.val (0,1)
    rw [← map_smul,← map_smul,← map_add]
    simp [Prod.smul_mk,Prod.mk_add_mk]
  rw [includeSL_apply,he]
  ext <;> simp [column,M,mul_comm]

variable [Finite F]

noncomputable def rankOne : SL(2,F) ≃* symplecticGroup (Fin 1) F :=
  (MulEquiv.ofBijective _ ⟨injective _,onto F⟩).trans
    (matrixEquiv (Module.finBasisOfFinrankEq F F (Module.finrank_self F))
      (ℓ := LinearMap.id) rfl)

noncomputable def rankOneProjective : PSL(2,F) ≃*
    (symplecticGroup (Fin 1) F ⧸ Subgroup.center (symplecticGroup (Fin 1) F)) :=
  QuotientGroup.congr _ _ (rankOne F) (by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (Subgroup.centerCongr (rankOne F) ⟨x,hx⟩).property
    · intro hy
      obtain ⟨x,hx⟩ := (Subgroup.centerCongr (rankOne F)).surjective ⟨y,hy⟩
      exact ⟨x.val,x.property,congrArg Subtype.val hx⟩)

end GI.Symplectic
