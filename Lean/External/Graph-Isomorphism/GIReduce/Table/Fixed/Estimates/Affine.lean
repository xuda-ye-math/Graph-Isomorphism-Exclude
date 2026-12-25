module

public import GIReduce.Table.Fixed.Estimates.Minimal
public import GITheory.Group.Affine.Multiplicity

@[expose] public section

/-!
# The nonabelian multiplicity estimate on every lifted affine series

The proof charges each layer separately against a prime valuation
of the primitive group order. The prime may depend on the layer.
-/

namespace GI.Tables.Fixed

open ChiefStep

variable {d k : ℕ} (x : ImageTask d k) (M : Subgroup x.P) [M.Normal]
    (hne : M ≠ ⊥) (hab : IsMulCommutative M)

include hne hab

theorem short_affine {B U : Subgroup x.P} [B.Normal] [U.Normal] (h : ChiefStep B U)
    (hna : ¬ IsMulCommutative (sectionGroup B U)) : Factor.ShortPower B U x.N := by
  let _ := section_normal (B := B) (U := U)
  obtain ⟨T,_,_,_,_,ι,_,_,⟨e⟩⟩ := h.section_minimal.power hna
  have hd : Nat.card (ι → T) ∣ Nat.card x.P := by
    rw [← Nat.card_congr e.toEquiv]
    exact (U.card_map_dvd _).trans U.card_subgroup_dvd_card
  have hf : Function.Injective (RightAction.ofPerm x.P.subtype).toPerm := by
    rw [RightAction.toPerm_ofPerm]
    exact x.P.subtype_injective
  have hm := x.primitive.affine_multiplicity hf hne hd
  rw [Nat.card_fin] at hm
  exact Factor.ShortPower.of_equiv e
    (hm.trans (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 x.rows)))

theorem affine_tail {B : Subgroup x.P} (D : Chain x.P x.b B) : D.narrow x.N := by
  induction D with
  | top => trivial
  | step A _ ih =>
    exact ⟨short_affine x M hne hab A.chief,ih⟩

omit hne hab in
theorem affine_narrow (x : ImageTask d k) (D : Chain x.P x.b ⊥)
    (M : Subgroup x.P) [M.Normal] (hne : M ≠ ⊥) (hab : IsMulCommutative M) :
    D.narrow x.N :=
  affine_tail x M hne hab D

end GI.Tables.Fixed
