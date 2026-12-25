module

public import GITheory.Position.Batches.PullScheme
public import GITheory.Position.Batches.Recombination

@[expose] public section

/-!
# Fixing a corrected lift in the span condition

Two corrected maps for the same element carrying the same source to
the same target differ on the left by an induced coefficient unit.
A corrected batch stabilizer permutes the extra units, so one can also
move such a unit across a fixed lift in either direction.
-/

namespace GI.Position.Batches

open Module

universe v

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {U W : Submodule F V} {R : Subalgebra F (RowEnd F U)} {e : V ≃ₗ[F] V}

theorem Context.entry_fixed (D : Context F H V C) {g : H} {d : Cˣ}
    (he : U.map (D.move g d).toLinearMap = W) (hi : induced C U ≤ R) (x : U) (y : V) :
    D.entry R x W y g ↔ ∃ a : Rˣ, D.move g d (a.val.val.unop x).val = y := by
  refine ⟨?_,fun ⟨a,ha⟩ => ⟨d,a,he,ha⟩⟩
  rintro ⟨u,a,hu,hy⟩
  obtain ⟨v,hv⟩ := D.move_inv g d
  obtain ⟨c,hc⟩ := D.move_mul g g⁻¹ u v
  rw [mul_inv_cancel,← hv] at hc
  have hf : U.map (D.move 1 c).toLinearMap = U := by
    rw [← hc]
    exact carry_mul hu (carry_inv he)
  have hid : U.map (D.move 1 1).toLinearMap = U := by
    rw [D.move_id]
    exact Submodule.map_id U
  obtain ⟨b,hb⟩ := D.restrict_diff_unit hid hf
  rw [restrict_one hid D.move_id,Units.val_one,one_mul] at hb
  refine ⟨a * includeUnit hi b,?_⟩
  change D.move g d (((a.val.val * b.val.val).unop x).val) = y
  rw [row_mul,← hb,restrict_apply,← hc,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,hy]

theorem slide_left (he : U.map e.toLinearMap = U) (h : ∀ a ∈ R, pull he a ∈ R) (a : Rˣ) :
    ∃ b : Rˣ, b.val.val * (restrictTo he).val = (restrictTo he).val * a.val.val := by
  refine ⟨pullUnit he h a,row_ext fun x => Subtype.ext ?_⟩
  rw [row_mul,row_mul,restrict_apply,pullUnit_apply]
  rfl

theorem slide_right (he : U.map e.toLinearMap = U)
    (h : ∀ a ∈ R, pull (carry_inv he) a ∈ R) (a : Rˣ) :
    ∃ b : Rˣ, a.val.val * (restrictTo he).val = (restrictTo he).val * b.val.val := by
  obtain ⟨b,hb⟩ := slide_left (carry_inv he) h a
  have hinv : restrictTo (carry_inv he) = (restrictTo he)⁻¹ := by
    apply Units.ext
    apply row_ext
    intro x
    exact Subtype.ext ((restrict_apply _ x).trans (restrict_inverse he x).symm)
  rw [hinv] at hb
  refine ⟨b,?_⟩
  have h' := congrArg (fun z => (restrictTo he).val * z * (restrictTo he).val) hb.symm
  rw [Units.mul_inv_cancel_left,mul_assoc (restrictTo he).val,Units.inv_mul_cancel_right] at h'
  exact h'

namespace Context.Corrections

variable {G X : Type v} [Group G] [DecidableEq X] {w : H →* Wreath G X}
  {B : Finset X} {D : Context F H V C} (E : D.Corrections (withinBatch w B) U)
  (s : Scheme) (t : ℕ) (g : D.batchGroup (withinBatch w B) U)

theorem left_unit (a : (E.extraFor (trim w B) t s)ˣ) :
    ∃ b : (E.extraFor (trim w B) t s)ˣ,
      b.val.val * (E.lift g).val = (E.lift g).val * a.val.val :=
  slide_left (E.carries g) (fun _ ha =>
    E.pull_for E (within_fixed w B g.property.1) (E.carries g) s ha) a

theorem right_unit (a : (E.extraFor (trim w B) t s)ˣ) :
    ∃ b : (E.extraFor (trim w B) t s)ˣ,
      a.val.val * (E.lift g).val = (E.lift g).val * b.val.val := by
  apply slide_right (E.carries g) _ a
  obtain ⟨v,hv⟩ := D.move_inv g.val (E.coeff g)
  have hh := within_fixed w B ((withinBatch w B).inv_mem g.property.1)
  have hp (e : V ≃ₗ[F] V) (he : U.map e.toLinearMap = U) (h : e = D.move g.val⁻¹ v) :
      ∀ a ∈ E.extraFor (trim w B) t s, pull he a ∈ E.extraFor (trim w B) t s := by
    subst e
    exact fun _ ha => E.pull_for E hh he s ha
  exact hp _ _ hv

end Context.Corrections
end GI.Position.Batches
