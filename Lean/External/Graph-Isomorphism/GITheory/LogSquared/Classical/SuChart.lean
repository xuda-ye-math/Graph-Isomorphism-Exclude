module

public import GITheory.LogSquared.Classical.SuAction

@[expose] public section

/-!
# Hyperbolic coordinates inside the catalogue unitary group
-/

namespace GI.LogSquared.Classical.Twist.Data.Unitary
open CFSG.Open GI.Height.OuterBudget.Unitary Multiplicative
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] [StarRing F] {n q : ℕ}

variable [Finite F] (d : Model F q)

include d in
theorem has_chart (n : ℕ) : ∃ e : V (Fin n) F ≃ₗ[F] Col (n+2) F,
    ∀ v w, B (e v) (e w) = form v w := by
  exact exists_coordinates d.moved (Fintype.equivOfCardEq (by simp; omega))

def chart (n : ℕ) := (has_chart d n).choose

theorem chart_form (v w : V (Fin n) F) :
    B (chart d n v) (chart d n w) = form v w := (has_chart d n).choose_spec v w

theorem lift_form (g : SU (Fin n) F) (x y : Col (n+2) F) :
    B (chart d n (g.val ((chart d n).symm x))) (chart d n (g.val ((chart d n).symm y))) =
      B x y := by
  rw [chart_form,preserve,← chart_form d,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

def lift (g : SU (Fin n) F) : StatedSU (n+2) q F :=
  realize d (((chart d n).symm.trans g.val).trans (chart d n))
    (by rw [LinearEquiv.det_conj,determinant]) (lift_form d g)

theorem lift_apply (g : SU (Fin n) F) (v : V (Fin n) F) :
    act (lift d g) (chart d n v) = chart d n (g.val v) := by
  erw [lift,act_realize]
  simp

def transport : SU (Fin n) F →* StatedSU (n+2) q F where
  toFun := lift d
  map_one' := by
    apply ext
    intro x
    obtain ⟨v,rfl⟩ := (chart d n).surjective x
    rw [lift_apply,act_one]
    rfl
  map_mul' g h := by
    apply ext
    intro x
    obtain ⟨v,rfl⟩ := (chart d n).surjective x
    rw [act_mul,lift_apply,lift_apply,lift_apply]
    rfl

theorem onto (g : StatedSU (n+2) q F) : ∃ h : SU (Fin n) F, lift d h = g := by
  let c := chart d n
  let u := (c.trans (act g)).trans c.symm
  have hu : u ∈ SU (Fin n) F := by
    apply (mem_SU _).mpr
    constructor
    · intro x y
      rw [← chart_form d,← chart_form d x y]
      simp only [u,c,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,invariant d]
    change LinearEquiv.det ((c.symm.symm.trans (act g)).trans c.symm) = _
    rw [LinearEquiv.det_conj,det_act d]
  refine ⟨⟨u,hu⟩,ext fun x => ?_⟩
  obtain ⟨v,rfl⟩ := c.surjective x
  change act _ (chart d n v) = _
  rw [lift_apply]
  exact c.apply_symm_apply _

end
end GI.LogSquared.Classical.Twist.Data.Unitary
