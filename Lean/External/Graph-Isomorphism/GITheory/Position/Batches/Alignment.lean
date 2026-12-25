module

public import GITheory.Position.Batches.Normalize
public import GITheory.Position.Batches.Recursive

@[expose] public section

/-!
# Alignment of one transporter branch

Write the independent product with the complement element first.
This lets us remove it using invariance of the cyclic span. The chosen
batch alignment and the prescribed branch tail form one corrected
span map. Removing this map leaves exactly the batch stabilizer. Its
fixed corrected lift and the complement commute, and normalization
moves a source unit across the lift to obtain the recursive equation.
-/

namespace GI.Position.Batches.Context

open Module MulOpposite

universe v

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C) {U W : Submodule F V} {x : U} {Y M : Subgroup H}
  {z : H} {d : Cˣ}

def aligns (U W : Submodule F V) (g : H) : Prop :=
  ∃ c : Cˣ, U.map (D.move g c).toLinearMap = W

theorem move_basic (g : H) : D.move g 1 = D.action.act g := by
  ext x
  rw [move_apply,Units.val_one,op_one,one_smul]

theorem strip_first (hu : U = D.orbitSpan Y x.val) (v : Y) (g : H)
    (h : D.aligns U W (v.val*g)) : D.aligns U W g := by
  obtain ⟨u,hu'⟩ := h
  obtain ⟨c,hc⟩ := D.move_inv v.val 1
  obtain ⟨a,ha⟩ := D.move_mul v.val⁻¹ (v.val*g) c u
  rw [inv_mul_cancel_left, ← hc, D.move_basic] at ha
  refine ⟨a,?_⟩
  rw [← ha]
  exact carry_mul (carry_inv (D.invariant hu v)) hu'

theorem strip_last (hz : U.map (D.move z d).toLinearMap = W) (g : M)
    (h : D.aligns U W (g.val*z)) : g.val ∈ D.batchGroup M U := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨c,hc⟩ := D.move_inv z d
  obtain ⟨a,ha⟩ := D.move_mul (g.val*z) z⁻¹ u c
  rw [mul_inv_cancel_right, ← hc] at ha
  refine ⟨g.property,a,?_⟩
  rw [← ha]
  exact carry_mul hu (carry_inv hz)

theorem alignment_required (hu : U = D.orbitSpan Y x.val) (v : Y) (m h₀ : H)
    {R : Subalgebra F (RowEnd F U)} {y : V}
    (h : D.entry R x W y (v.val*m*h₀)) : D.aligns U W (m*h₀) := by
  rw [mul_assoc] at h
  obtain ⟨c,_,hc,_⟩ := h
  exact D.strip_first hu v _ ⟨c,hc⟩

theorem eligible (hu : U = D.orbitSpan Y x.val) (v : Y) (m : M)
    (hz : U.map (D.move z d).toLinearMap = W)
    {R : Subalgebra F (RowEnd F U)} {y : V}
    (h : D.entry R x W y (v.val*m.val*z)) : m.val ∈ D.batchGroup M U :=
  D.strip_last hz m (D.alignment_required hu v _ _ h)

theorem corrected_commutes (hc : D.Commutes Y M) (v : Y) {g : H} (hg : g ∈ M)
    (a : Cˣ) (u : V) :
    D.move g a (D.action.act v.val u) = D.action.act v.val (D.move g a u) := by
  rw [move_apply,move_apply,D.commutes,hc g hg v.val v.property]

namespace Corrections

variable {D} {G X : Type v} [Group G] [DecidableEq X] {w : H →* Wreath G X}
  {B : Finset X} (E : D.Corrections (withinBatch w B) U)
  (s : Scheme) (t : ℕ)

theorem aligned (hu : U = D.orbitSpan Y x.val) (hc : D.Commutes Y (withinBatch w B))
    (hz : U.map (D.move z d).toLinearMap = W) {y : U} {y' : V} (hy : D.move z d y.val = y')
    (g : D.batchGroup (withinBatch w B) U) (v : Y) :
    D.entry (E.extraFor (trim w B) t s) x W y' (v.val*g.val*z) ↔
      E.passes x y g v.val (E.extraFor (trim w B) t s) := by
  obtain ⟨a,ha⟩ := D.move_mul v.val g.val 1 (E.coeff g)
  obtain ⟨b,hb⟩ := D.move_mul (v.val*g.val) z a d
  rw [← ha,D.move_basic] at hb
  have hmap : U.map (D.move (v.val*g.val*z) b).toLinearMap = W := by
    rw [← hb]
    exact carry_mul (carry_mul (D.invariant hu v) (E.carries g)) hz
  rw [D.entry_fixed hmap (E.induced_for (trim w B) t s)]
  have hfix (f : (E.extraFor (trim w B) t s)ˣ) :
      D.move (v.val*g.val*z) b (f.val.val.unop x).val = y' ↔
      D.action.act v.val (((f.val.val * (E.lift g).val).unop x).val) = y.val := by
    rw [← hb,LinearEquiv.trans_apply,LinearEquiv.trans_apply,← hy,
      (D.move z d).injective.eq_iff,D.corrected_commutes hc v g.property.1,
      row_mul,lift_apply]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨k,hk⟩ := E.right_unit s t g f
    rw [hfix,hk] at hf
    exact ⟨k,hf⟩
  · rintro ⟨k,hk⟩
    obtain ⟨f,hf⟩ := E.left_unit s t g k
    exact ⟨f,(hfix f).mpr (by rw [hf]; exact hk)⟩

end Corrections

end GI.Position.Batches.Context
