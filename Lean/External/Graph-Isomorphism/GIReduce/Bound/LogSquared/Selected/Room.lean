module

public import GIReduce.Bound.LogSquared.Selected.Dispatch
public import GIReduce.Bound.LogSquared.Boards.Total
public import GIReduce.Bound.LogSquared.Joined.Panel

@[expose] public section

/-!
# Bounds supplied by the path to a preliminary chart
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Selected
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open Focused
universe v z

open Track GI.Faithful.Ordinary.Frame.Mixed
variable {d w u N e a t work calls : ℕ} {j : Internal d} {c : Rules}
    {R : Frame j} {Y : Mixed.State} (main : GI.CFSG) (path : Reaches R e Y)

open GI.Abelian.Preliminary

theorem positions {I : Type} [Fintype I] {K : I → Type} [∀ i, Group (K i)]
    {v : I → ℕ} (hv : ∀ i, GI.Abelian.Preliminary.Admissible (K i) (v i)) :
    Fintype.card I ≤ total v := by
  have hp (i : I) : 1 ≤ v i := by
    obtain ⟨_,V,_,_,_,_,_,_,_,hi,hs⟩ := hv i
    have := hi.nontrivial
    have ht : 1 < Nat.card V := Finite.one_lt_card_iff_nontrivial.mpr this
    by_contra! h
    rw [show v i = 0 by omega,pow_zero] at hs
    omega
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,total] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i))

include main path
theorem extent : Y.mass ≤ Cost.extent j e ∧ Y.topDomain ≤ Cost.extent j e := by
  have h := (by decide : 2 ≤ 16).trans j.min_measure
  have hm : (power e).eval (d+2) j.measure ≤ Cost.extent j e :=
    (Child.power_bound e d j.measure h).trans (Nat.pow_le_pow_right
      (Nat.mul_pos (by omega) (by omega)) (by unfold Child.sizePower; omega))
  exact ⟨(full_mass main path).trans hm,((Y.domain_le _).trans (Y.weight_le _)).trans
    ((full_cost main path).trans hm)⟩

theorem room : Y.mass ≤ Joined.room j e ∧ Y.topDomain ≤ Joined.room j e := by
  have h := (Nat.le_mul_of_pos_left (Cost.extent j e) (by omega : 0 < d+2)).trans
    (Nat.le_self_pow (by unfold Marks.exponent; omega : Marks.exponent ≠ 0) _)
  exact ⟨(extent main path).1.trans h,(extent main path).2.trans h⟩

theorem padded {k r : ℕ} (h : 2 * (k*r) ≤ Y.mass * Boards.span d) :
    k*r ≤ Joined.room j e := by
  apply (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
  apply h.trans
  rw [Joined.room,mul_pow,Nat.mul_comm Y.mass]
  exact Nat.mul_le_mul (Marks.narrow d) ((extent main path).1.trans
    (Nat.le_self_pow (by unfold Marks.exponent; omega) _))

end GI.LogSquared.Wide.Selected
end
