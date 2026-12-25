module

public import GITheory.Algebra.Finite.Blocks
public import GITheory.Algebra.Finite.InnerLabels
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

@[expose] public section

/-!
# A two-sided ideal is cut out by a central idempotent

In a semisimple ring the implication eR(1-e) = 0 forces the
opposite corner to vanish as well. The proof uses a single
inner inverse. We also record the assertion for annihilators.
-/

noncomputable section

namespace GI.Auxiliary.Residue.Parts

open GI.FiniteAlgebra Module

variable {R : Type*} [Ring R] [IsSemisimpleRing R]

theorem corner {e : R} (hi : IsIdempotentElem e) (h : ∀ x : R, e*x*e = e*x) (x : R) :
    e*x = x*e := by
  let b := x*e - e*x*e
  have hb : b*e = b := by
    dsimp [b]
    rw [sub_mul,mul_assoc,hi.eq,mul_assoc (e*x),hi.eq]
  have hz : e*b = 0 := by
    dsimp [b]
    rw [mul_sub,← mul_assoc,← mul_assoc,← mul_assoc,hi.eq,sub_self]
  obtain ⟨y,hy⟩ := inner_inverse b
  have he : b*y = b*y*e := by
    calc
      b*y = b*(e*y) := by rw [← mul_assoc,hb]
      _ = b*y*e := by rw [← h y,← mul_assoc b (e*y) e,← mul_assoc b e y,hb]
  have : b = 0 := by
    calc
      b = b*y*b := hy.symm
      _ = b*y*e*b := congrArg (· * b) he
      _ = 0 := by rw [mul_assoc,hz,mul_zero]
  exact (h x).symm.trans (sub_eq_zero.mp this).symm

theorem central_ideal (I : Ideal R) [I.IsTwoSided] :
    ∃ e, IsIdempotentElem e ∧ (∀ x : R, e*x = x*e) ∧ ∀ x, x ∈ I ↔ x*e = x := by
  obtain ⟨e,he,hi⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  have hm (x : R) : x ∈ I ↔ x*e = x := by
    rw [hi,Ideal.mem_span_singleton']
    exact ⟨fun ⟨a,ha⟩ => by rw [← ha,mul_assoc,he.eq],fun h => ⟨x,h⟩⟩
  have hh := (hm e).mpr he.eq
  exact ⟨e,he,corner he (fun _ => (hm _).mp (I.mul_mem_right _ hh)),hm⟩

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem visible (e : Label R) {y : N} (hne : y ≠ 0) (hy : e.val • y = y)
    {r : R} (hr : r ≠ 0) (he : e.val * r = r) : ∃ v : N, r • v ≠ 0 := by
  obtain ⟨a,ha,hc,h⟩ := central_ideal (annihilator R N)
  by_contra! hn
  have hr' := (h r).mp (mem_annihilator.mpr hn)
  have hne' : a * e.val ≠ 0 := by
    intro hz
    have hx : a * (e.val * r) = r := by rw [he,hc,hr']
    rw [← mul_assoc,hz,zero_mul] at hx
    exact hr hx.symm
  have hi := IsIdempotentElem.mul_of_commute (show Commute a e.val from hc _) ha e.property.1
  have hz (x : R) : a * e.val * x = x * (a * e.val) := by
    rw [mul_assoc,e.property.2.1,← mul_assoc,hc x,mul_assoc]
  have ht := (e.property.2.2.2 _ hi hz (by rw [mul_assoc,e.property.1.eq])).resolve_left hne'
  have hm : e.val ∈ annihilator R N := (h _).mpr ((hc _).symm.trans ht)
  exact hne (hy.symm.trans (mem_annihilator.mp hm y))

end GI.Auxiliary.Residue.Parts
