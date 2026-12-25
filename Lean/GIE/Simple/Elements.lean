module

public import GIE.Simple.Diagonals

@[expose] public section

/-! # Element alphabets force the projections to be normal -/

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

def display (n : T ≃ Fin u) : MulAut T →* Perm (Fin u) where
  toFun g := n.permCongr g.toEquiv
  map_one' := by ext x; simp [permCongr_apply]
  map_mul' g h := by ext x; simp [permCongr_apply]

theorem display_at (n : T ≃ Fin u) (g : MulAut T) (x : T) :
    display n g (n x) = n (g x) := by simp [display,permCongr_apply]

def elements [IsSimpleGroup T] [Group.IsPerfect T] (n : T ≃ Fin u) : Alphabet T u where
  t := (exists_ne (1 : T)).choose
  nt := (exists_ne (1 : T)).choose_spec
  perm := display n
  visible := by
    by_contra! h
    apply Group.IsPerfect.not_isMulCommutative T
    apply isMulCommutative_iff.mpr
    intro a b
    have e := h a (n b)
    rw [display_at,MulAut.conj_apply] at e
    exact mul_inv_eq_iff_eq_mul.mp (n.injective e)

namespace Chart

variable [IsSimpleGroup T] [Group.IsPerfect T] (c : Chart q r T)
variable [DecidableEq T] (n : T ≃ Fin u) {hr : 0 < r}

theorem element_split (h : (detector c (elements n) hr).agrees) : q.split := by
  apply separate c _ (independent c _ h)
  intro i
  constructor
  rintro _ ⟨x,rfl⟩ g
  obtain ⟨p,hp,⟨pi,ei⟩,_⟩ :=
    imitate c _ h i i (n (proj c i x)) (n (proj c i x)) (fun _ => g)
  change display n (spin c (elements n) i p) (n (proj c i x)) =
    display n (MulAut.conj g) (n (proj c i x)) at ei
  rw [display_at,display_at,evaluate _ _ _ hp,pi,MulAut.conj_apply] at ei
  exact ⟨_,n.injective ei⟩

end Chart

end GIE.Descent.Gap
