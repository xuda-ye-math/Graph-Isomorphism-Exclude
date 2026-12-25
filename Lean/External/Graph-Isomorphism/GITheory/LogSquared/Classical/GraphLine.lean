module

public import GITheory.LogSquared.Classical.Double
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# The invariant line of a phase-cancelling graph

Summing over the graph gives a nonzero operator by independence of
the doubled basis. Its image is fixed under the graph. Translating a
fixed vector along the first coordinate gives distinct eigenweights.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module

variable {U Z K W : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K]
    [AddCommGroup W] [Module K W] (D : Data U Z K)
    (C : (U × U) → (W ≃ₗ[K] W)) (e : U ≃+ U)

def Cancels : Prop := ∀ z w, D.phase z w * D.phase (e z) (e w) = 1

def Fixed (v : W) : Prop := ∀ z, C (z,e z) v = v

theorem graph_mul (ha : D.doubled.Acts C) (he : D.Cancels e) (z w : U) (x : W) :
    C (z,e z) (C (w,e w) x) = C (z+w,e (z+w)) x := by
  rw [ha,D.doubled_phase,he z w,one_smul,map_add]
  rfl

theorem graph_vector [Fintype U] [Nontrivial W] (ha : D.doubled.Acts C) (he : D.Cancels e) :
    ∃ v : W, v ≠ 0 ∧ Fixed C e v := by
  let T : End K W := ∑ z : U, (C (z,e z)).toLinearMap
  have hi := (D.doubled.independent C ha).comp (fun z => (z,e z))
    (fun _ _ h => congrArg Prod.fst h)
  have hn : T ≠ 0 := by
    intro h
    have hz : ∑ z : U, (1 : K) • (C (z,e z)).toLinearMap = 0 := by
      simp only [one_smul]
      exact h
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hi (fun _ => 1) hz 0)
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ext h)
  refine ⟨T x,hx,fun z => ?_⟩
  simp only [T,LinearMap.sum_apply,map_sum,LinearEquiv.coe_coe]
  exact Fintype.sum_equiv (Equiv.addLeft z) _ _ fun w => D.graph_mul C e ha he z w x

theorem pure_weight (z w t : U) :
    D.doubled.weight (z,0) (w,t) = D.weight z w := by
  simp [doubled,weight,doubleForm]

theorem translate_eigen (ha : D.doubled.Acts C) {v : W} (hf : Fixed C e v) (z w : U) :
    C (w,e w) (C (z,0) v) = D.weight z w • C (z,0) v := by
  rw [D.doubled.commutes C ha,pure_weight,hf w]

theorem translate_independent (ha : D.doubled.Acts C) {v : W}
    (hn : v ≠ 0) (hf : Fixed C e v) : LinearIndependent K (fun z => C (z,0) v) := by
  have h (z : U) : C (z,0) v ≠ 0 := fun he =>
    hn ((C (z,0)).injective (he.trans (map_zero _).symm))
  exact GI.Vector.Affine.Slots.joint_independent (fun w => (C (w,e w)).toLinearMap)
    _ D.weight h D.distinct (D.translate_eigen C e ha hf)

end GI.LogSquared.Classical.Twist.Data
