module

public import GITheory.Position.Batches.Family
public import GITheory.Position.Batches.PullScheme
public import GITheory.Table.Closure

@[expose] public section

/-!
# Compatibility of the batch relaxation

The first two corrected maps have the same target span. Their quotient
identifies the two source spans. Transport the product of the second
inverse extra unit and the third extra unit back along that quotient.
Together with the first source unit this gives a witness for the
three-entry law, independent of every choice of correction.
-/

namespace GI.Position.Batches

open Module

universe v

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]

theorem Context.entry_ternary (D : Context F H V C) {U U' W W' : Submodule F V}
    {x : U} {x' : U'} {y : V} {g h k : H}
    {R : Subalgebra F (RowEnd F U)} {R' : Subalgebra F (RowEnd F U')}
    (hg : D.entry R x W y g) (hh : D.entry R' x' W y h) (hk : D.entry R' x' W' y k)
    (ht : ∀ d : Cˣ, ∀ he : U.map (D.move (g*h⁻¹) d).toLinearMap = U',
      ∀ a ∈ R', pull he a ∈ R) : D.entry R x W' y (g*h⁻¹*k) := by
  obtain ⟨u,a,hu,h₁⟩ := hg
  obtain ⟨v,b,hv,h₂⟩ := hh
  obtain ⟨w,c,hw,h₃⟩ := hk
  obtain ⟨v',hi⟩ := D.move_inv h v
  obtain ⟨d,hd⟩ := D.move_mul g h⁻¹ u v'
  rw [← hi] at hd
  have he : U.map (D.move (g*h⁻¹) d).toLinearMap = U' := by
    rw [← hd]
    exact carry_mul hu (carry_inv hv)
  have hy : (D.move (g*h⁻¹) d).ofSubmodules U U' he (a.val.val.unop x) = b.val.val.unop x' := by
    apply Subtype.ext
    rw [LinearEquiv.ofSubmodules_apply,← hd,LinearEquiv.trans_apply,h₁,← h₂,
      LinearEquiv.symm_apply_apply]
  let f := pullUnit he (ht d he) (b⁻¹*c)
  have hc : b.val.val * (b⁻¹*c).val.val = c.val.val :=
    congrArg (fun z : R'ˣ => z.val.val) (mul_inv_cancel_left b c)
  have hx : D.move (g*h⁻¹) d ((a*f).val.val.unop x).val = (c.val.val.unop x').val := by
    change D.move (g*h⁻¹) d ((a.val.val * f.val.val).unop x).val = _
    rw [row_mul,pullUnit_apply he (ht d he),hy,← row_mul,hc]
  obtain ⟨l,hl⟩ := D.move_mul (g*h⁻¹) k d w
  refine ⟨l,a*f,?_,?_⟩
  · rw [← hl]
    exact carry_mul he hw
  · rw [← hl,LinearEquiv.trans_apply,hx,h₃]

namespace Family

variable {D : Context F H V C} {G X : Type v} [Group G] [DecidableEq X]
  {w : H →* Wreath G X} {t : ℕ} (A : Family D w t) (x y : V)
  (E : A.Choices x) {L : Type*} [Group L] (η : L →* H)

theorem compatible : Compatible ((subsets w).comap η) (A.cell x y E η) where
  moves _ _ _ h := h.1
  ternary i i' j j' g h k hg hh hk := by
    have hz : (subsets w).act i (η g * (η h)⁻¹) = i' := by
      rw [RightAction.act_mul,hg.1,← hh.1,RightAction.act_inv]
    refine ⟨((subsets w).comap η).act_ternary hg.1 hh.1 hk.1,?_⟩
    rw [map_mul,map_mul,map_inv]
    apply D.entry_ternary hg.2 hh.2 hk.2
    exact fun _ he _ ha => (E i).pull_for (E i') hz he A.scheme ha

theorem cell_coset (B B' : Finset X) :
    ∃ a : CosetAnswer L, a.solutions = A.cell x y E η B B' :=
  (A.compatible x y E η).entry B B'

theorem relaxed_ternary
    (ho : ∀ B ∈ A.batches, ∀ g, (subsets w).act B (η g) ∈ A.batches) :
    TernaryClosed (A.relaxed x y E η) := by
  intro g h k hg hh hk B hb
  let σ := (subsets w).comap η
  let B' := σ.act (σ.act B g) h⁻¹
  have hb' : B' ∈ A.batches := ho _ (ho B hb g) h⁻¹
  have he : h ∈ A.cell x y E η B' (σ.act B g) := by
    have hm := hh B' hb'
    change h ∈ A.cell x y E η B' (σ.act (σ.act (σ.act B g) h⁻¹) h) at hm
    rwa [RightAction.inv_act] at hm
  change g*h⁻¹*k ∈ A.cell x y E η B (σ.act B (g*h⁻¹*k))
  rw [σ.act_mul, σ.act_mul]
  exact (A.compatible x y E η).ternary (hg B hb) he (hk B' hb')

end Family
end GI.Position.Batches
