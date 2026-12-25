module

public import GIReduce.Algebra.Finite.Nonunit.Scan
public import GIReduce.Algebra.Finite.Norm

@[expose] public section

/-!
# A nonzero singular element from a proper self-centralizing subfield

All choices in the construction use the input coordinates. The first
positive twist is followed by an inverse test, a linear preimage for
the m-th power and one norm preimage on the supplied basis.
-/

noncomputable section

namespace GI.FiniteAlgebra.Nonunit

open Module

variable {p e : ℕ} [Fact p.Prime] {L B : Type*}
  [Field L] [Algebra (ZMod p) L] [Ring B] [Algebra (ZMod p) B]
  [Finite L] [Nontrivial B] [DecidableEq L]
  (φ : L →ₐ[ZMod p] B) (a : Coordinates (ZMod p) B) (b : Basis (Fin e) (ZMod p) L)

def normalize (hm : Maximal φ) (i : ℕ) (y : B) (hu : i < e)
    (h : First φ i y) (hy : IsUnit y) : {x : B // x ≠ 0 ∧ ¬ IsUnit x} := by
  have he : e = finrank (ZMod p) L :=
    ((finrank_eq_card_basis b).trans (Fintype.card_fin _)).symm
  obtain ⟨hi,_,ht,hf⟩ := h
  have hd : i ∣ e := he.symm ▸ minimal_dvd (u := hy.unit) hi (hy.unit_spec.symm ▸ ht) hf
  let m := e / i
  have hh : i*m = finrank (ZMod p) L := (Nat.mul_div_cancel' hd).trans he
  let c := Coordinates.fromBasis b
  let w := (c.solve a φ.toLinearMap (y^m)).getD 0
  have hw : φ w = y^m := c.solve_getD a φ.toLinearMap _ ((φ.mem_range).mp (scalarPower hm ht hh))
  let D := fixedField (ZMod p) L i
  let t : D := ⟨w,fixed ht hy hw⟩
  have hn : t ≠ 0 := by
    intro h0
    have h1 : w = 0 := congrArg Subtype.val h0
    rw [h1,map_zero] at hw
    exact (hy.pow m).ne_zero hw.symm
  let z := Units.mk0 t hn
  let r := normPreimage p b m (p^i-1) (p^e-1) z⁻¹
  refine ⟨φ r * y - 1,singular hi (hu.trans_eq he) (Nat.div_pos hu.le hi) hh
    (ht.scaled r) (corrected ht hi hh z hw ?_)⟩
  have hr := normPreimage_degrees b z⁻¹
  rw [relative hi hh,fixedField_finrank _ _ hi.ne' (he ▸ hd)] at hr
  exact hr

variable [Finite B]

def twisted (hm : Maximal φ) (hp : ¬Function.Surjective φ) :
    {x : B // x ≠ 0 ∧ ¬ IsUnit x} := by
  have he : e = finrank (ZMod p) L :=
    ((finrank_eq_card_basis b).trans (Fintype.card_fin _)).symm
  let c := Coordinates.fromBasis b
  let z := (scan φ a c p (e-1)).getD (0,0)
  have hz : z.1 < e ∧ First φ z.1 z.2 :=
    scan_full φ a c (Nat.card_zmod _).symm he hm hp
  match h : a.solve a (LinearMap.mulLeft (ZMod p) z.2) 1 with
  | some w =>
    exact normalize φ a b hm _ _ hz.1 hz.2 (IsUnit.of_mul_eq_one w
      (a.solve_some a _ _ h))
  | none =>
    refine ⟨z.2,hz.2.2.1,fun hv => ?_⟩
    obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hv
    exact a.solve_none a _ _ h w hw

end GI.FiniteAlgebra.Nonunit
