module

public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Packet

@[expose] public section

/-!
# Local work for the coordinate table and scalar recovery

Count the actual local cell costs. The fixed structural charge includes
their compressed records, generator lists, testing two directions of
annihilator inclusion on every sample and the residual affine solve.
-/

namespace GI.Faithful.Ordinary.TopPrincipal.Fourth

open GI.Bound GI.Tables GI.Vector.Affine.Frame.Coordinate

def localWork (u : Monomial) : Monomial :=
  ((Monomial.mk 0 529).product u).plus ⟨0,688⟩

variable {d p b : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d} {hd : 5 ≤ d}
    (hz : N.Bounds (j.single hd).measure) (hm : N.dimension ≤ j.measure^2)
    (E : Engine N b) (x : N.VectorPair)

def structureCharge :=
  let l := Fintype.card P ^ 2 + 1
  E.calls * (l + N.gens.length) + l * (2 * (N.width^2+1)) + (N.dimension + 1)^30

def fee := E.setup + E.entryWork x + structureCharge E

set_option exponentiation.threshold 1024 in
include hm in
theorem calls_le : E.calls ≤ j.measure^(2*(132*2)) :=
  E.calls_bound.trans ((Nat.pow_le_pow_left hm _).trans_eq (pow_mul _ 2 (132*2)).symm)

set_option exponentiation.threshold 1024 in
include hz hm in
theorem structureCharge_le : structureCharge E ≤ j.measure^688 := by
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans h₂)
  have nw := (Nat.pow_le_pow_left (j.single_size hd) 6).trans_eq (pow_mul _ 13 6).symm
  have ng := hz.gens.trans ((Nat.pow_le_pow_left (j.single_size hd) 12).trans_eq
    (pow_mul _ 13 12).symm)
  have nl := Size.plus h₂ (Size.mul (hz.degree.trans nw) (hz.degree.trans nw)) h₁
  have nt := Size.plus h₂ (Size.mul (hz.width.trans nw) (hz.width.trans nw)) h₁
  rw [← sq] at nl nt
  have na := Size.mul (calls_le hm E) (Size.plus h₂ nl ng)
  have nb := Size.mul nl (Size.mul (Size.one h₂) nt)
  have nc := (Nat.pow_le_pow_left (Size.plus h₂ hm h₁) 30).trans_eq
    (pow_mul _ _ 30).symm
  exact Size.plus h₂ (Size.plus h₂ na nb) nc

set_option exponentiation.threshold 1024 in
include hz hm in
theorem fee_le {u : Monomial} (hb : b ≤ u.eval (Scales.mk d).F j.measure) :
    fee E x ≤ (localWork u).eval (Scales.mk d).F j.measure := by
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos h₂)
  rw [Monomial.product_eval]
  simp only [Monomial.eval,pow_zero,one_mul]
  refine Nat.add_le_add ?_ (structureCharge_le hz hm E)
  have h := Nat.add_le_add E.limit (E.entryWork_bound x)
  rw [Nat.add_comm b,← Nat.succ_mul] at h
  exact h.trans (Nat.mul_le_mul (Size.plus h₂ (calls_le hm E)
    (Size.one ((by decide : 1 ≤ 2).trans h₂))) hb)

end GI.Faithful.Ordinary.TopPrincipal.Fourth
