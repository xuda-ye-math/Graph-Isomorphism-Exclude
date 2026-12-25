module

public import GIReduce.Bound.Ordinary.Enlarge.Focus.Rows

@[expose] public section

/-!
# Separating the retained top from the short permutation

Two actions descend through a surjection when their common kernel
is its kernel. A computed section suffices to read both coordinates.
The order of the first image can only decrease.
-/

namespace GI.Faithful.Linked.Input.MovingRows

open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

variable {G V : Type} [Group G] [Group V] {d m s a u v : ℕ} {B : Type}

def pair (f : G →* Perm u) (g : G →* Perm v) : G →* Perm (u+v) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp (f.prod g))

theorem pair_ker (f : G →* Perm u) (g : G →* Perm v) (x : G) :
    pair f g x = 1 ↔ f x = 1 ∧ g x = 1 := by
  let e := finSumFinEquiv.permCongrHom.toMonoidHom.comp
    (Equiv.Perm.sumCongrHom (Fin u) (Fin v))
  have h : Function.Injective e :=
    finSumFinEquiv.permCongrHom.injective.comp Equiv.Perm.sumCongrHom_injective
  change e ((f.prod g) x) = 1 ↔ _
  rw [← map_one e,h.eq_iff]
  exact Prod.ext_iff

theorem image_le (f : V →* Perm u) (e : G →* V) :
    Nat.clog 2 (Nat.card (f.comp e).range) ≤ Nat.clog 2 (Nat.card f.range) := by
  apply Nat.clog_mono_right 2
  apply Subgroup.card_le_of_le
  rintro _ ⟨x,rfl⟩
  exact ⟨e x,rfl⟩

theorem image_bound (R : Numbered d u V) (e : G →* V) :
    Nat.clog 2 (Nat.card (R.action.comp e).range) ≤ Nat.clog 2 (Nat.card V) := by
  let := Finite.of_injective _ R.injective
  exact (image_le R.action e).trans (Nat.clog_mono_right 2
    (Nat.card_le_card_of_surjective _ R.action.rangeRestrict_surjective))

structure Fit (R : Numbered d s G) (a : ℕ) (B : Type) where
  split : Split R
  small : split.t ≤ 4*a
  bound : Nat.clog 2 (Nat.card split.top.range) ≤ Nat.clog 2 (Nat.card B)

def descend (R : Numbered d s G) (e : V →* G) (pick : G → V)
    (he : Function.RightInverse pick e) (f : V →* Perm u) (g : V →* Perm v)
    (hk : ∀ x, e x = 1 ↔ f x = 1 ∧ g x = 1)
    (hu : u ≤ s) (hv : v ≤ s) (ha : v ≤ 4*a)
    (hb : Nat.clog 2 (Nat.card f.range) ≤ Nat.clog 2 (Nat.card B)) : Fit R a B := by
  let F := e.liftOfRightInverseAux pick he f (fun x h => ((hk x).mp h).1)
  let H := e.liftOfRightInverseAux pick he g (fun x h => ((hk x).mp h).2)
  have hf (x : V) : F (e x) = f x := MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _
  have hg (x : V) : H (e x) = g x := MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _
  refine ⟨⟨u,v,F,H,?_,hu,hv⟩,ha,?_⟩
  · intro x y h
    rw [← mul_inv_eq_one,← map_inv,← map_mul] at h
    rw [← mul_inv_eq_one]
    obtain ⟨z,hz⟩ := he.surjective (x*y⁻¹)
    rw [← hz] at h ⊢
    rw [hk,← hf,← hg]
    exact Prod.ext_iff.mp h
  apply le_trans _ hb
  apply Nat.clog_mono_right 2
  apply Subgroup.card_le_of_le
  rintro _ ⟨x,rfl⟩
  obtain ⟨z,rfl⟩ := he.surjective x
  exact ⟨z,(hf z).symm⟩

end GI.Faithful.Linked.Input.MovingRows
