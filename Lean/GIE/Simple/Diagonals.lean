module

public import GIE.Simple.Letters

@[expose] public section

/-! # Pair agreement rules out every nontrivial diagonal relation -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.FiniteAlgebra.Transport GIE.Labels GI.LogSquared
open GI.LogSquared.QuotientChief GIE.Machine
open scoped Classical

open GI.RAM.First.Affine.Chart Equiv
open GIE.Tuples (Tuple rename)

variable {q : Gap} {u k : ℕ}
open GI.Tables.Label GI.Tables.Label.Columns
variable {T : Type} [Group T] {r : ℕ}

namespace Chart

variable [IsSimpleGroup T] [Group.IsPerfect T] (c : Chart q r T)
variable [DecidableEq T] (A : Alphabet T u)
variable {hr : 0 < r}

theorem imitate (h : (detector c A hr).agrees) (i j : Fin r) (a b : Fin u) (v : Fin r → T) :
    ∃ p ∈ q.P, (dest c A i p = i ∧ move c A i p a = A.perm (MulAut.conj (v i)) a) ∧
      (dest c A j p = j ∧ move c A j p b = A.perm (MulAut.conj (v j)) b) := by
  obtain ⟨g,hg⟩ := onto c v⁻¹
  obtain ⟨p,hp,l,m⟩ := h (tag i a) (tag j b) g.val⁻¹
  refine ⟨p⁻¹,q.P.inv_mem hp,?_,?_⟩
  · change (points c A).act (tag i a) g.val⁻¹⁻¹ = (points c A).act (tag i a) p⁻¹ at l
    rw [inv_inv,inner_at _ _ _ _ (inner c g),hg,Pi.inv_apply,inv_inv,at_point] at l
    exact Prod.mk.inj (finProdFinEquiv.injective l.symm)
  · change (points c A).act (tag j b) g.val⁻¹⁻¹ = (points c A).act (tag j b) p⁻¹ at m
    rw [inv_inv,inner_at _ _ _ _ (inner c g),hg,Pi.inv_apply,inv_inv,at_point] at m
    exact Prod.mk.inj (finProdFinEquiv.injective m.symm)

theorem independent (h : (detector c A hr).agrees) : Independent c := by
  intro i j si _ f hf
  by_contra ne
  obtain ⟨v,x,hx⟩ := A.visible
  let y := (A.perm f).symm x
  have e : A.perm f y = x := apply_symm_apply _ _
  obtain ⟨p,hp,⟨pi,ei⟩,pj,ej⟩ := imitate c A h i j y x (Factors.single j v)
  rw [GI.Simple.mem_factor.mp (Factors.single_mem j v) i ne,map_one,map_one,Perm.one_apply] at ei
  rw [Factors.single_apply] at ej
  have m : spin c A j p * f = f * spin c A i p := by
    apply MulEquiv.ext
    intro z
    obtain ⟨w,rfl⟩ := si z
    rw [MulAut.mul_apply,MulAut.mul_apply,hf,evaluate c A p hp,evaluate c A p hp,pj,pi,hf]
  have a := DFunLike.congr_fun (congrArg A.perm m) y
  rw [map_mul,map_mul,Perm.mul_apply,Perm.mul_apply,e] at a
  change move c A j p x = A.perm f (move c A i p y) at a
  exact hx (ej.symm.trans (a.trans (by rw [ei,e])))

end Chart

end GIE.Descent.Gap
