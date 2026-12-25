module

public import GITheory.Group.Height.Outer.Orthogonal.Recognize.Space
public import GITheory.Group.Height.Outer.Orthogonal.Sylow.Transfer
public import GITheory.Group.Height.Outer.Orthogonal.Levi.Core

@[expose] public section

/-!
# Alternatives for projected translations

Normalize the image Sylow group. Each automorphic image then lifts
to a maximal normal p-subgroup in the corresponding overgroup. The
linear dichotomy applies because the central quotient is injective
on the chosen Sylow.
-/

namespace GI.Height.OuterBudget.Quad.Recognize

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z] {R : QuadraticForm F Z}

variable [Finite F] [Finite Z] (hr : Regular R)
    {T : Type*} [Group T] (q : Omega R →* T) {A S : Subgroup (Omega R)}

include hr in
theorem faithful_on (hk : q.ker ≤ Subgroup.center (Omega R))
    (hs : ∀ g ∈ S, g.val (left F Z) = left F Z) : Set.InjOn q (S : Set (Omega R)) := by
  intro x hx y hy he
  have hm : x*y⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  exact mul_inv_eq_one.mp (central_fix hr _ (hk hm) (hs _ (S.mul_mem hx (S.inv_mem hy))))

theorem nonzero_lift (hk : q.ker ≤ Subgroup.center (Omega R)) (a : MulAut T)
    (he : A.map q = ((H hr).map q).map a.toMonoidHom) : A ≠ ⊥ := by
  have : Nontrivial Z := Module.finrank_pos_iff.mp hr.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : Z)
  intro h
  have hx' : a (q (shift hr x)) ∈ A.map q := by
    rw [he,map_H]
    exact ⟨_,⟨x,rfl⟩,rfl⟩
  rw [h,Subgroup.map_bot,Subgroup.mem_bot] at hx'
  apply hx
  apply shift_projective hr q hk
  change q (shift hr x) = q (shift hr 0)
  rw [shift_zero,map_one]
  exact a.map_eq_one_iff.mp hx'

theorem abelian_lift (hk : q.ker ≤ Subgroup.center (Omega R)) (a : MulAut T)
    (hs : ∀ g ∈ S, g.val (left F Z) = left F Z) (ha : A ≤ S)
    (he : A.map q = ((H hr).map q).map a.toMonoidHom) :
    ∀ g ∈ A, ∀ k ∈ A, g*k = k*g := by
  have h (g : Omega R) (hg : g ∈ A) : ∃ x, a (q (shift hr x)) = q g := by
    have hm : q g ∈ A.map q := ⟨g,hg,rfl⟩
    rw [he,map_H] at hm
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := hm
    exact ⟨x,hx⟩
  intro g hg k hK
  obtain ⟨x,hx⟩ := h g hg
  obtain ⟨y,hy⟩ := h k hK
  apply faithful_on hr q hk hs (ha (A.mul_mem hg hK)) (ha (A.mul_mem hK hg))
  rw [map_mul,map_mul,← hx,← hy,← map_mul,← map_mul,← map_mul,← map_mul,
    ← shift_add,← shift_add,add_comm]

def Extra (S : Subgroup (Omega R)) (X : Subgroup T) : Prop :=
  ∃ D : Submodule F (Model F Z), Full (modelQ R) D ∧ Stable S D ∧
    flag (Omega R) (modelQ R) D ≤ S ∧ X = (flag (Omega R) (modelQ R) D).map q

theorem alternatives (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center (Omega R))
    (S : Sylow (ringChar F) (Omega R)) (hh : H hr ≤ S.toSubgroup)
    (a : MulAut T) (ha : (S.toSubgroup.map q).map a.toMonoidHom = S.toSubgroup.map q) :
    ((H hr).map q).map a.toMonoidHom = (H hr).map q ∨
      Extra q S.toSubgroup (((H hr).map q).map a.toMonoidHom) := by
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let _ : Finite (Omega R) := Finite.of_injective (fun g : Omega R => g.val.toFun)
    (fun _ _ h => Subtype.ext (LinearEquiv.ext (congrFun h)))
  let _ : Finite T := Finite.of_surjective q hq
  have hs := sylow_axis hr S.isPGroup hh
  have hP : S.toSubgroup ≤ axis R := fun g hg => (mem_axis g).mpr
    ⟨1,one_ne_zero,by rw [one_smul,hs g hg]⟩
  obtain ⟨P,A,hsp,has,hn,hm,he⟩ := Sylows.transfer q hq hk S hP hh
    (axis_normalizes hr) (fun M hp hn => axis_max hr M hp hn S hs) a ha
  rcases dichotomy hr S.isPGroup hh hsp has (nonzero_lift hr q hk a he)
    hn hm (abelian_lift hr q hk a hs has he) with h|⟨hf,hf'⟩
  · left
    apply Eq.symm
    apply Subgroup.eq_of_le_of_card_ge
    · rw [← he]
      exact Subgroup.map_mono h
    rw [Subgroup.card_map_of_injective (show Function.Injective a.toMonoidHom from a.injective)]
  refine Or.inr ⟨space A,hf,space_stable (hsp.trans hn),hf'.ge.trans has,?_⟩
  exact he.symm.trans (congrArg (Subgroup.map q) hf')

end GI.Height.OuterBudget.Quad.Recognize
