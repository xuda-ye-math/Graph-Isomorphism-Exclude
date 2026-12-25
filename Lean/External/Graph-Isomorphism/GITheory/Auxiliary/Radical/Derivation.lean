module

public import GITheory.Auxiliary.Radical.Bimodule

@[expose] public section

/-!
# Derivations of finite semisimple algebras are inner

Use the signed diagonal against (x,y) ↦ x δ(y). The negative of
its sum is an origin. Only additivity and the Leibniz rule are needed.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra

variable {F C D V : Type*} [Field F] [Ring C] [Ring D] [Algebra F C] [Algebra F D]
    [AddCommGroup V] [Module F V]

namespace Actions

variable (A : Actions F C C V) (δ : C →+ V)

def pair : C →+ C →+ V :=
  AddMonoidHom.mk' (fun x => (A.left x).toAddMonoidHom.comp δ) fun x y =>
    AddMonoidHom.ext fun z => by simp

theorem identity (h : A.rule δ) (a x y : C) :
    A.pair δ x (y*a) = A.left (x*y) (δ a) + A.post a (A.left x (δ y)) := by
  change A.left x (δ (y*a)) = _
  rw [h,map_add,A.left_mul,A.mixed]

theorem inner [Finite C] [IsSemisimpleRing C] (h : A.rule δ) :
    ∃ w : V, ∀ c, A.bracket w c = δ c := by
  obtain ⟨d⟩ := Diagonal.exists_witness C V
  refine ⟨-(∑ i, A.left (d.x i) (δ (d.y i))),fun c => ?_⟩
  have he := d.balance c (A.pair δ)
  simp_rw [A.identity δ h] at he
  have ht : ∑ i, A.left (d.x i*d.y i) (δ c) = -(δ c) := by
    have ha := LinearMap.congr_fun
      (show (∑ i, A.left (d.x i*d.y i)) = -1 by rw [← map_sum,d.mass,map_neg,map_one])
      (δ c)
    simpa only [LinearMap.sum_apply,LinearMap.neg_apply,one_apply_eq_self] using ha
  rw [Finset.sum_add_distrib,ht,← map_sum] at he
  have eq : A.left c (∑ i, A.left (d.x i) (δ (d.y i))) =
      -δ c + A.post c (∑ i, A.left (d.x i) (δ (d.y i))) := by
    rw [map_sum]
    change ∑ i, A.left (c*d.x i) (δ (d.y i)) = _ at he
    simp_rw [A.left_mul] at he
    exact he
  change A.left c (-_) - A.post c (-_) = _
  rw [map_neg,map_neg,eq]
  abel

end Actions

end GI.Auxiliary.Radical
