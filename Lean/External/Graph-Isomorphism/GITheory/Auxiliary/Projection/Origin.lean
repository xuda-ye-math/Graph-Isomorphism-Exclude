module

public import GITheory.Auxiliary.Projection.Test

@[expose] public section

/-!
# Simultaneous change of origin after two successful tests

Right multiplication by the chosen corrections preserves the sets
of allowed operators. They may act trivially on the permutation
labels. The two tests use the old target before either shift.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {x y z : V} {p q : (RowEnd F V)ˣ} {a b : RowEnd F V}
  {U W : Submodule F V}
  {P Q : Set (RowEnd F V)}

def Keeps (P : Set (RowEnd F V)) (p : (RowEnd F V)ˣ) : Prop :=
  ∀ a ∈ P, a*p.val ∈ P

def shift (y : V) (p q : (RowEnd F V)ˣ) := push y (p*q)⁻¹

theorem shift_swap (h : p.val*q.val = q.val*p.val) :
    shift y p q = shift y q p := by
  rw [shift,shift,show p*q = q*p from Units.ext h]

theorem shifted_iff {u v : (RowEnd F V)ˣ} (h : p.val*v.val = v.val*p.val) :
    push (push x u) v = shift y p q ↔ push (push x (u*p)) (v*q) = y := by
  rw [shift,← push_mul,← push_mul,show u*p*(v*q) = u*v*(p*q) by
    rw [mul_assoc,← mul_assoc p,show p*v = v*p from Units.ext h,mul_assoc v,← mul_assoc]]
  rw [push_mul (u*v)]
  exact ⟨fun e => by rw [e,inv_push],fun e => by rw [← e,push_inv]⟩

namespace Stage

variable {S : Stage P Q x} [Finite (RowEnd F V)]

theorem Pass.target (h : S.Pass y p) (hp : p.val ∈ P) (hq : q.val ∈ S.E) :
    shift y p q ∈ S.newU := by
  apply h.cancel hp
  rw [shift,mul_inv_rev,push_mul,inv_push]
  exact push_space (inverse_mem S.E hq) (gen _ _)

omit [Finite (RowEnd F V)] in
theorem Pass.forward (h : S.Pass y p) (hp : p.val ∈ P) {u : (RowEnd F V)ˣ}
    (hu : S.Pass y (u*p)) : push x u ∈ S.newU :=
  h.cancel hp hu.member

theorem Live.shift (e : S.Live y) (hp : p.val ∈ P) (hq : q.val ∈ Q)
    (kp : Keeps P p) (kq : Keeps Q q) (h : S.Pass y p) (j : S.flip.Pass y q) :
    S.next.Live (Projection.shift y p q) := by
  refine ⟨h.target hp (j.previous e.flip hq),?_,?_⟩
  · rw [shift_swap (S.cross _ hp _ hq)]
    exact j.target hq (h.previous e hp)
  · intro u v hu hv eq
    have he := (shifted_iff (S.cross _ hp _ hv)).mp eq
    obtain ⟨hu',hv'⟩ := e.both (kp u.val hu) (kq v.val hv) he
    exact ⟨h.forward hp hu',j.forward hq hv'⟩

end Stage

end GI.Auxiliary.Projection
