module

public import GIReduce.LogSquared.Positions.ChartChild

@[expose] public section

/-!
# The target test algebra acts on the source of the inverse entry
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.FiniteAlgebra Module
variable {F H V C : Type} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {R : Context F H V C} {Y M : Subgroup H} {U : Submodule F V}
  (E : R.Corrections M U) (x y : U) (hu : U = R.orbitSpan Y x.val)
  (hc : R.Commutes Y M) (L : Subgroup (R.batchGroup M U))
  (g : R.batchGroup M U) (v : Y)

theorem undo_unit (T : Subalgebra F (RowEnd F U)) (x y : U) :
    (∃ a : Tˣ, a.val.val.unop x = y) ↔ ∃ a : Tˣ, a.val.val.unop y = x := by
  have step (s t : U) (a : Tˣ) (h : a.val.val.unop s = t) :
      ∃ b : Tˣ, b.val.val.unop t = s := by
    refine ⟨a⁻¹,?_⟩
    rw [← h,← row_mul,show a.val.val * (↑a⁻¹ : T).val = 1 from
      congrArg (fun u : T => u.val) a.mul_inv,row_one]
  exact ⟨fun ⟨a,h⟩ => step x y a h,fun ⟨a,h⟩ => step y x a h⟩

include hu hc in
theorem inverse_entry :
    E.passes x y g v.val (E.testAlgebra L) ↔
      R.entry (E.testAlgebra L) y U x.val (g.val*v.val)⁻¹ := by
  let w := (R.restriction hu).act v ((E.lift g).val.unop x)
  obtain ⟨b,hb⟩ := R.move_mul g.val v.val (E.coeff g) 1
  rw [R.move_basic] at hb
  have he : U.map (R.move (g.val*v.val) b).toLinearMap = U := by
    rw [← hb]
    exact carry_mul (E.carries g) (R.invariant hu v)
  have hw : R.move (g.val*v.val) b x.val = w.val := by
    rw [← hb,LinearEquiv.trans_apply]
    exact (R.restriction_apply hu v ((E.lift g).val.unop x)).symm
  obtain ⟨c,hc'⟩ := R.move_inv (g.val*v.val) b
  have hi : U.map (R.move (g.val*v.val)⁻¹ c).toLinearMap = U := by
    rw [← hc']
    exact carry_inv he
  rw [R.entry_fixed hi (E.induced_le L)]
  refine Iff.trans (b := ∃ a : (E.testAlgebra L)ˣ, a.val.val.unop w = y) ?_ ?_
  · apply exists_congr
    intro a
    rw [row_mul,(E.test_central Y L hc a.val.property) v.val v.property _
      w (R.restriction_apply hu v _).symm,Subtype.val_inj]
  · rw [undo_unit]
    apply exists_congr
    intro a
    rw [← hc',LinearEquiv.symm_apply_eq,hw,Subtype.val_inj]

end Mixed
end GI.LogSquared.Positions
end

