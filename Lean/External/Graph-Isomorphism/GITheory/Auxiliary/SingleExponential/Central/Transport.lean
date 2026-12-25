module

public import GITheory.Auxiliary.SingleExponential.Central.Factor
public import GITheory.Auxiliary.SingleExponential.Central.Parity

@[expose] public section

/-!
# Transport of the normalized lifts between simple factors

A transition in the chosen complement fixes every free letter. The
only possible change is to exchange the two common letters. It fixes
the double inverter and reverses the three-cycle, hence reverses the
normalized lift as well. In either case the scalar defect is preserved.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Matrix.GeneralLinearGroup Subgroup

variable {F G E : Type} [Field F] [Group G] [Group E]

open Equiv Equiv.Perm

variable {X : Type} [Fintype X] [LinearOrder X] {a b : X} {hab : a ≠ b}

theorem flip_cycle (hab : a ≠ b) (i : Point a b) :
    flip a b (cycle hab i) = (cycle hab i)⁻¹ := by
  apply Subtype.ext
  change swap a b * (swap a b * swap b i.val) * (swap a b)⁻¹ =
    (swap a b * swap b i.val)⁻¹
  rw [← mul_assoc,swap_mul_self,one_mul,mul_inv_rev,swap_inv,swap_inv]

theorem flip_double (hab : a ≠ b) (d : Spare a b) :
    flip a b (d.double hab) = d.double hab := by
  apply Subtype.ext
  change swap a b * (swap a b * swap d.left.val d.right.val) * (swap a b)⁻¹ = _
  rw [← mul_assoc,swap_mul_self,one_mul,swap_inv]
  exact (separate d.left.property.1 d.left.property.2
    d.right.property.1 d.right.property.2).symm.eq

namespace Factor

variable {D : Extension F E G} {f f' : alternatingGroup X →* G}
    (B : Factor D f hab) (C : Factor D f' hab) (hx : 9 ≤ Nat.card X) (g : E)

theorem identify (i : Point a b) (d : Spare a b) (hi : d.Avoids i) (r u : E)
    (hr : D.p r = f (d.double hab)) (hu : D.p u = f (cycle hab i))
    (h3 : u ^ 3 = 1) (hrv : MulAut.conj r u = u⁻¹) : u = B.x i :=
  (inverted h3 hrv).symm.trans (B.normal.eval i d hi r u hr hu)

private theorem conj_conj (r u : E) :
    MulAut.conj (MulAut.conj g r) (MulAut.conj g u) = MulAut.conj g (MulAut.conj r u) :=
  (conjugate (MulAut.conj g).toMonoidHom r u).symm

include hx

theorem same (h : ∀ y, MulAut.conj (D.p g) (f y) = f' y) (i : Point a b) :
    MulAut.conj g (B.x i) = C.x i := by
  obtain ⟨d,hd⟩ := Spare.fresh hab hx [i] (by simp)
  obtain ⟨r,hr⟩ := D.onto (f (d.double hab))
  refine C.identify i d (hd i (by simp)) (MulAut.conj g r) _ ?_ ?_ ?_ ?_
  · rw [conjugate,hr,h]
  · rw [conjugate,B.normal.image,h]
  · rw [← map_pow,B.normal.power,map_one]
  · rw [conj_conj,B.normal.inverted D.central i d (hd i (by simp)) hr,map_inv]

theorem reversed (h : ∀ y, MulAut.conj (D.p g) (f y) = f' (flip a b y)) (i : Point a b) :
    MulAut.conj g (B.x i) = (C.x i)⁻¹ := by
  obtain ⟨d,hd⟩ := Spare.fresh hab hx [i] (by simp)
  obtain ⟨r,hr⟩ := D.onto (f (d.double hab))
  apply inv_eq_iff_eq_inv.mp
  refine C.identify i d (hd i (by simp)) (MulAut.conj g r) _ ?_ ?_ ?_ ?_
  · rw [conjugate,hr,h,flip_double]
  · rw [map_inv,conjugate,B.normal.image,h,flip_cycle,map_inv,inv_inv]
  · rw [inv_pow,← map_pow,B.normal.power,map_one,inv_one]
  · rw [map_inv,conj_conj,B.normal.inverted D.central i d (hd i (by simp)) hr,map_inv]

theorem same_sign (h : (∀ i, MulAut.conj g (B.x i) = C.x i) ∨
    (∀ i, MulAut.conj g (B.x i) = (C.x i)⁻¹)) : B.sign = C.sign := by
  obtain ⟨d,_⟩ := Spare.fresh hab hx [] (by simp)
  have e := fixed D.p D.central (MonoidHom.mem_ker.mp B.defect.property) g
  rw [← B.pair _ _ d.ne,map_pow,map_mul] at e
  apply congrArg D.χ
  apply Subtype.ext
  rw [← B.pair _ _ d.ne,← e]
  rcases h with h | h
  · rw [h,h,C.pair _ _ d.ne]
  rw [h,h,← mul_inv_rev,inv_pow,C.pair _ _ d.ne.symm]
  have he : C.defect * C.defect = 1 := (pow_two _).symm.trans C.square
  exact congrArg Subtype.val (eq_inv_of_mul_eq_one_left he).symm

end Factor

end GI.Auxiliary.SingleExponential.Central
