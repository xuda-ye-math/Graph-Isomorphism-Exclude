module

public import GITheory.Group.Height.Outer.Orthogonal.Odd.Parity
public import GITheory.Group.Orthogonal.Witt
public import GITheory.Group.Symplectic.Coordinates

@[expose] public section

/-!
# Projection onto the symplectic extension plane

Split off all the hyperbolic pairs. In characteristic two the remaining
line contributes nothing to the polar form. Dual coordinates on an
extension field turn the resulting pairing into the determinant pairing.
-/

namespace GI.Height.OuterBudget.Quad.OddSpace

open QuadraticMap Module GI.Symplectic

variable {F E V Z : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [AddCommGroup Z] [Module F Z]

/-- The polar pairing descends to the extension plane, with a nonzero kernel. -/
structure Projection (Q : QuadraticForm F V) (ℓ : E →ₗ[F] F) where
  p : V →ₗ[F] E × E
  onto : Function.Surjective p
  pairing : ∀ x y, polar Q x y = pair ℓ (p x) (p y)
  kernel : ∃ u : V, u ≠ 0 ∧ p u = 0

theorem line_polar [Finite Z] (R : QuadraticForm F Z)
    (hd : finrank F Z = 1) (hc : (2 : F) = 0) (x y : Z) : polar R x y = 0 := by
  let _ := Module.Finite.of_finite (R := F) (M := Z)
  by_cases hx : x = 0
  · simp [hx,polar]
  have ht : Submodule.span F {x} = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hx).trans hd.symm)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp
    (show y ∈ Submodule.span F {x} by rw [ht]; trivial)
  rw [polar_smul_right,polar_self,nsmul_eq_mul,Nat.cast_ofNat,hc,zero_mul,smul_zero]

theorem determinant (ℓ : E →ₗ[F] F) (hc : (2 : F) = 0) (x y : E × E) :
    ℓ ((x.1 + y.1) * (x.2 + y.2)) =
      ℓ (x.1*x.2) + ℓ (y.1*y.2) + pair ℓ x y := by
  have hneg (a : F) : -a = a := neg_eq_of_add_eq_zero_left (by rw [← two_mul,hc,zero_mul])
  rw [pair, map_sub,sub_eq_add_neg,hneg,mul_add,add_mul,add_mul,mul_comm y.1 x.2,
    _root_.map_add,_root_.map_add,_root_.map_add]
  abel

variable {Q : QuadraticForm F V} {ℓ : E →ₗ[F] F}

theorem of_coordinates [Finite Z] (R : QuadraticForm F Z)
    (hd : finrank F Z = 1) (hc : (2 : F) = 0) (e : ((E × E) × Z) ≃ₗ[F] V)
    (he : ∀ x, Q (e x) = ℓ (x.1.1 * x.1.2) + R x.2) :
    Nonempty (Projection Q ℓ) := by
  let p := (LinearMap.fst F (E × E) Z).comp e.symm.toLinearMap
  have hp (x) : p (e x) = x.1 := by simp [p]
  refine ⟨p,fun x => ⟨e (x,0),hp _⟩,?_,?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [hp,hp,polar,← _root_.map_add,he,he,he,Prod.fst_add,Prod.snd_add,
      Prod.fst_add,Prod.snd_add,determinant ℓ hc,QuadraticMap.map_add R,line_polar R hd hc]
    abel
  let _ := Module.Finite.of_finite (R := F) (M := Z)
  have : Nontrivial Z := finrank_pos_iff.mp (by omega : 0 < finrank F Z)
  obtain ⟨z,hz⟩ := exists_ne (0 : Z)
  refine ⟨e (0,z),?_,hp _⟩
  exact (map_ne_zero_iff _ e.injective).mpr (by simp [hz])

theorem projection [Finite F] [Finite V] [Finite E] (hQ : Q.radical = ⊥)
    (hc : (2 : F) = 0) {n : ℕ} (hd : finrank F V = 2*n + 1)
    (b : Basis (Fin n) F E) (hℓ : ℓ 1 = 1) : Nonempty (Projection Q ℓ) := by
  obtain ⟨Z,_,_,_,R,e,_,hz,he⟩ := GI.Orthogonal.split hQ n hd.ge
  let d := (LinearEquiv.prodAssoc F E E Z).trans
    (b.equivFun.prodCongr ((dualEquiv b hℓ).prodCongr (LinearEquiv.refl F Z)))
  apply of_coordinates R (by omega) hc (d.trans e)
  intro x
  rw [LinearEquiv.trans_apply,he]
  exact congrArg (· + R x.2) (dot_dual b ℓ x.1.1 x.1.2)

end GI.Height.OuterBudget.Quad.OddSpace
