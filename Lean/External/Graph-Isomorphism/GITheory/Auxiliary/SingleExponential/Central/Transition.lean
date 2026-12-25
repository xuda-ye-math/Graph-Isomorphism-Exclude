module

public import GITheory.Group.Simple.Conjugation
public import Mathlib.GroupTheory.Complement

@[expose] public section

/-!
# Transition automorphisms of a simple power

We use the left action on the factors. The coordinate at the image of
an index depends only on the value at the original index. A complement
to the inner automorphisms of one factor gives a complement to a normal
power in the ambient group, without requiring a faithful action there.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open GI.Simple Subgroup

variable {I T : Type*} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]

def transition (e : MulAut (I → T)) (i : I) : MulAut T where
  toFun x := e (fun _ => x) (factorPerm e i)
  invFun x := e.symm (fun _ => x) i
  left_inv x := by
    have h := (moves_factorPerm e i).symm.coordinate_eq
      (fun _ => e (fun _ => x) (factorPerm e i)) (e (fun _ => x)) rfl
    rwa [e.symm_apply_apply] at h
  right_inv x := by
    have h := (moves_factorPerm e i).coordinate_eq
      (fun _ => e.symm (fun _ => x) i) (e.symm (fun _ => x)) rfl
    rwa [e.apply_symm_apply] at h
  map_mul' x y := congrFun (map_mul e (fun _ => x) (fun _ => y)) (factorPerm e i)

theorem transition_eval (e : MulAut (I → T)) (i : I) (g : I → T) :
    transition e i (g i) = e g (factorPerm e i) :=
  (moves_factorPerm e i).coordinate_eq (fun _ => g i) g rfl

@[simp] theorem transition_one (i : I) : transition (1 : MulAut (I → T)) i = 1 := by
  apply MulEquiv.ext
  intro x
  rfl

theorem transition_mul (u v : MulAut (I → T)) (i : I) :
    transition (u*v) i = transition u (factorPerm v i) * transition v i := by
  apply MulEquiv.ext
  intro x
  change u (v (fun _ => x)) (factorPerm (u*v) i) =
    transition u (factorPerm v i) (v (fun _ => x) (factorPerm v i))
  rw [transition_eval,map_mul]
  rfl

theorem transition_inner (z : I → T) (i : I) :
    transition (MulAut.conj z) i = MulAut.conj (z i) := by
  apply MulEquiv.ext
  intro x
  change MulAut.conj z (fun _ => x) (factorPerm (MulAut.conj z) i) = _
  rw [factorPerm_conj]
  rfl

def allowed (I : Type*) (D : Subgroup (MulAut T)) : Subgroup (MulAut (I → T)) where
  carrier := {e | ∀ i, transition e i ∈ D}
  one_mem' := fun i => by rw [transition_one]; exact D.one_mem
  mul_mem' := fun {x y} h k i => by
    rw [transition_mul]
    exact D.mul_mem (h _) (k i)
  inv_mem' := fun {x} h i => by
    have he := transition_mul x x⁻¹ i
    rw [mul_inv_cancel,transition_one] at he
    rw [eq_inv_of_mul_eq_one_right he.symm]
    exact D.inv_mem (h _)

variable {A : Type*} [Group A] {N : Subgroup A} [N.Normal] (e : N ≃* (I → T))
    (D : Subgroup (MulAut T))

def reduced := (allowed I D).comap (conjugation e)

theorem complement (trivial : ∀ t : T, MulAut.conj t ∈ D → t = 1)
    (adjust : ∀ u : MulAut T, ∃ t, u * MulAut.conj t ∈ D) :
    N.IsComplement' (reduced e D) := by
  apply IsComplement'.symm
  apply isComplement'_of_disjoint_and_mul_eq_univ
  · rw [Subgroup.disjoint_def]
    intro g hg hn
    let n : N := ⟨g,hn⟩
    have h : e n = 1 := by
      funext i
      apply trivial
      rw [← transition_inner,← conjugation_inner]
      exact hg i
    exact congrArg Subtype.val ((map_eq_one_iff e e.injective).mp h)
  apply Set.eq_univ_iff_forall.mpr
  intro g
  choose z hz using fun i => adjust (transition (conjugation e g) i)
  let n := e.symm z
  have hk : g * n.val ∈ reduced e D := by
    intro i
    rw [map_mul,conjugation_inner,transition_mul,transition_inner,factorPerm_conj]
    simpa only [n,e.apply_symm_apply,Equiv.Perm.one_apply] using hz i
  exact ⟨_,hk,_,N.inv_mem n.property,mul_inv_cancel_right _ _⟩

end GI.Auxiliary.SingleExponential.Central
