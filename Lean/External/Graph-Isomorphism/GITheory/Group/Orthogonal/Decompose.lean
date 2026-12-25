module

public import GITheory.Group.Orthogonal.Plane
public import GITheory.Group.Classical.Forms

@[expose] public section

/-!
# Coordinates for iterated hyperbolic splitting

The orthogonal complement remains nonsingular for the quadratic
radical, even when its polar form has a nonzero kernel.
-/

namespace GI.Orthogonal

open QuadraticMap ClassicalGroup

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {Q : QuadraticForm F V}

namespace Plane

variable (P : Plane Q)

theorem dimension [Finite V] : Module.finrank F V = 2 + Module.finrank F P.rest := by
  let _ := Module.Finite.of_finite (R := F) (M := V)
  rw [← P.coords.finrank_eq,Module.finrank_prod,Module.finrank_prod,Module.finrank_self]

theorem radical (hQ : Q.radical = ⊥) : P.tail.radical = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_radical_iff'.mp hz
  have he : P.coords ((0,0),z) = z.val := by
    change (0 : F) • P.u + (0 : F) • P.v + z.val = _
    simp
  apply Subtype.ext
  apply (Submodule.eq_bot_iff _).mp hQ
  apply mem_radical_iff'.mpr
  refine ⟨h₁,fun v => ?_⟩
  obtain ⟨x,rfl⟩ := P.coords.surjective v
  rw [← he,← map_add,P.value,P.value]
  simp [h₂]

end Plane

def empty (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    Space (Fin 0) F V ≃ₗ[F] V where
  toFun x := x.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := (0,0,x)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) rfl)
  right_inv _ := rfl

def peel (n : ℕ) (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    Space (Fin (n+1)) F V ≃ₗ[F] ((F × F) × Space (Fin n) F V) where
  toFun x := ((x.1 0,x.2.1 0),fun i => x.1 i.succ,fun i => x.2.1 i.succ,x.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := (Fin.cons x.1.1 x.2.1,Fin.cons x.1.2 x.2.2.1,x.2.2.2)
  left_inv x := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
    all_goals cases i using Fin.cases <;> simp
  right_inv x := by simp

theorem peel_value {n : ℕ} (x : Space (Fin (n+1)) F V) :
    quadratic Q x = (peel n F V x).1.1 * (peel n F V x).1.2 +
      quadratic Q (peel n F V x).2 := by
  rw [quadratic,dotProduct,Fin.sum_univ_succ,add_assoc]
  rfl

def reindex {ι ι' : Type*} (e : ι ≃ ι') (F V : Type*) [Field F]
    [AddCommGroup V] [Module F V] : Space ι F V ≃ₗ[F] Space ι' F V :=
  let t := LinearEquiv.funCongrLeft F F e.symm
  t.prodCongr (t.prodCongr (LinearEquiv.refl _ _))

theorem reindex_value {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι ≃ ι') (x : Space ι F V) : quadratic Q (reindex e F V x) = quadratic Q x :=
  congrArg (· + Q x.2.2) (e.symm.sum_comp (fun i => x.1 i * x.2.1 i))

end GI.Orthogonal
