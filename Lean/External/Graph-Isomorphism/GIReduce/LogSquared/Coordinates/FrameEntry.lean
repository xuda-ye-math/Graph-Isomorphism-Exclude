module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Units

@[expose] public section

/-! # A rank-one column of the conjugated matrix units fixes the scale of a frame -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.FrameScale

open GI.Vector.Coordinates.Decompose Module
open scoped _root_.Classical
variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {n m : ℕ} (b : Basis (Fin n) F V) (c : Basis (Fin m) F W) (e : V ≃ₗ[F] W)

def conjugated (j k : Fin n) (r s : Fin m) :=
  c.repr (e.conj (Units.matrix b j k) (c s)) r

theorem rank_one (j k : Fin n) (r s : Fin m) :
    conjugated b c e j k r s = b.repr (e.symm (c s)) k * c.repr (e (b j)) r := by
  rw [conjugated,LinearEquiv.conj_apply_apply,Units.matrix,LinearMap.smulRight_apply,
    Basis.coord_apply,map_smul,map_smul,Finsupp.smul_apply,smul_eq_mul]

theorem nonzero_corner (j : Fin n) :
    ∃ r s : Fin m, conjugated b c e j j r s ≠ 0 := by
  by_contra! h
  have he : e.conj (Units.matrix b j j) = 0 := by
    apply c.ext
    intro s
    apply c.repr.injective
    rw [LinearMap.zero_apply,map_zero]
    exact Finsupp.ext fun r => h r s
  have hz := e.conj.injective (he.trans (map_zero e.conj).symm)
  exact b.ne_zero j (by simpa only [Units.on_basis, ite_true, LinearMap.zero_apply] using LinearMap.congr_fun hz (b j))

def cornerTest (j : Fin n) (i : Fin (m*m)) : Bool :=
  decide (conjugated b c e j j (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 ≠ 0)

theorem first_corner (j : Fin n) :
    ∃ i, (List.ofFn (id : Fin (m*m) → Fin (m*m))).find? (cornerTest b c e j) = some i := by
  obtain ⟨r,s,h⟩ := nonzero_corner b c e j
  apply Option.ne_none_iff_exists'.mp
  intro hn
  apply List.find?_eq_none.mp hn (finProdFinEquiv (r,s)) (List.mem_ofFn.mpr ⟨_,rfl⟩)
  simp only [cornerTest,Equiv.symm_apply_apply,decide_eq_true_eq]
  exact h

end GI.LogSquared.Coordinates.FrameScale
end
