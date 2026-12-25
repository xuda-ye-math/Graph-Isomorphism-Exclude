module

public import GITheory.LogSquared.Models.PolarLine

@[expose] public section

/-!
# An isotropic binary tail completes the split orthogonal form
-/

namespace GI.LogSquared.Models
open Matrix Module GI.Simple.ClassicalBridge _root_.CFSG.Open
open scoped MatrixGroups
variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    {Q : QuadraticForm F V}
open GI.ClassicalGroup
variable {Z : Type} [AddCommGroup Z] [Module F Z] [Finite Z] {n : ℕ}

variable (facts : PolarFacts) (hn : 20 ≤ finrank F V) (hr : Q.polarBilin.Nondegenerate)
    (h : 5 ≤ n) (R : QuadraticForm F Z) (e : Space (Fin n) F Z ≃ₗ[F] V)
    (he : ∀ x, Q (e x) = ClassicalGroup.quadratic R x)


include facts hn hr h he in
theorem split_kernel (hd : finrank F Z = 2) (P : Orthogonal.Plane R) :
    SmallCentralKernel (Central (Orthogonal.omegaGroup Q)) := by
  let _ := Module.Finite.of_finite (R := F) (M := P.rest)
  have hP := P.dimension
  let _ : Subsingleton P.rest := finrank_zero_iff.mp (by omega : finrank F P.rest = 0)
  let _ : Unique P.rest := ⟨⟨0⟩,fun _ => Subsingleton.elim _ _⟩
  let u : (Fin (n+1) ⊕ Fin (n+1) → F) ≃ₗ[F] Space (Fin (n+1)) F P.rest :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ F F).trans
      ((LinearEquiv.refl F _).prodCongr LinearEquiv.prodUnique.symm)
  let w := u.trans (Orthogonal.peel n F P.rest)
  let t : ((F × F) × Space (Fin n) F P.rest) ≃ₗ[F] Space (Fin n) F Z :=
    { toFun := fun x => (x.2.1,x.2.2.1,P.coords (x.1,x.2.2.2))
      invFun := fun x => ((P.coords.symm x.2.2).1,x.1,x.2.1,(P.coords.symm x.2.2).2)
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_add' := by intro x y; exact Prod.ext rfl (Prod.ext rfl (map_add P.coords (x.1,x.2.2.2) (y.1,y.2.2.2)))
      map_smul' := by intro a x; exact Prod.ext rfl (Prod.ext rfl (map_smul P.coords a (x.1,x.2.2.2))) }
  intro H _ _ _ q hq hc
  refine polar_transport hn hr (StatedQuadPlus (n+1) F) ((w.trans t).trans e) one_ne_zero ?_
    (facts.plus (by omega)) q hq hc
  intro x
  rw [LinearEquiv.trans_apply,he,one_mul]
  let y := Orthogonal.peel n F P.rest (u x)
  change y.2.1 ⬝ᵥ y.2.2.1 + R (P.coords (y.1,y.2.2.2)) =
    ∑ i, x (.inl i) * x (.inr i)
  rw [P.value]
  have hz : P.tail y.2.2.2 = 0 := by
    rw [Subsingleton.elim y.2.2.2 0, map_zero]
  rw [hz,add_zero,add_comm,Fin.sum_univ_succ]
  rfl

end GI.LogSquared.Models
