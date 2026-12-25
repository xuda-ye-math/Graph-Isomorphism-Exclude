module

public import GITheory.Vector.Affine.Principal.Layer
public import GITheory.Vector.Affine.Normal

@[expose] public section

/-!
# Adjoining the endomorphism-field units

For restriction arguments only, enlarge the acting group by the units
of its commutant. The subspaces stable under U and those units are stable
under the entire layer algebra. The group is used only in the proof.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

open GI.Vector.Affine

abbrev ScalarUnit := (ρ.intertwiners ⊤)ˣ

def enriched : LinearRight F (G × ρ.ScalarUnit) V where
  act x := ρ.act x.1 * (x.2⁻¹ : ρ.ScalarUnit).val.val
  act_one v := by
    change (ρ.act 1 * ((1 : ρ.ScalarUnit)⁻¹).val.val) v = v
    rw [inv_one,ρ.act_one_op,one_mul]
    rfl
  act_mul x y v := by
    have hc := (ρ.intertwines_iff _ _).mp (y.2⁻¹ : ρ.ScalarUnit).val.property x.1
      (Subgroup.mem_top _)
    change (ρ.act (x.1*y.1) * ((x.2*y.2)⁻¹).val.val) v =
      ((ρ.act y.1 * y.2⁻¹.val.val) * (ρ.act x.1 * x.2⁻¹.val.val)) v
    rw [ρ.act_mul_op,mul_inv_rev]
    change (ρ.act y.1 * ρ.act x.1 * (y.2⁻¹.val.val * x.2⁻¹.val.val)) v = _
    rw [mul_assoc,mul_assoc,← mul_assoc (ρ.act x.1),hc,mul_assoc]

theorem enriched_simple (hs : ρ.Simple) : ρ.enriched.Simple := by
  intro W hw
  apply hs
  intro g
  have he : ρ.enriched.act (g,1) = ρ.act g := by
    change ρ.act g * ((1 : ρ.ScalarUnit)⁻¹).val.val = _
    rw [inv_one]
    exact mul_one _
  rw [← he]
  exact hw _

abbrev enrichedGroup (U : Subgroup G) := U.prod (⊤ : Subgroup ρ.ScalarUnit)

theorem enriched_contains {U : Subgroup G} {g : G × ρ.ScalarUnit}
    (hg : g ∈ ρ.enrichedGroup U) : ρ.enriched.act g ∈ ρ.layerAlgebra U :=
  (ρ.layerAlgebra U).mul_mem (ρ.layer_mem hg.1)
    (ρ.layer_contains U (g.2⁻¹ : ρ.ScalarUnit).val.property)

theorem enriched_stable (he : IsField (ρ.intertwiners ⊤)) {U : Subgroup G}
    {W : Submodule F V} (hw : StableOn ρ.enriched (ρ.enrichedGroup U) W)
    {T : End F V} (ht : T ∈ ρ.layerAlgebra U) : ∀ v ∈ W, T v ∈ W := by
  induction ht using Algebra.adjoin_induction with
  | mem T ht =>
    rcases ht with ht | ⟨g,rfl⟩
    · by_cases hz : T = 0
      · exact fun v _ => hz.symm ▸ (show (0 : End F V) v ∈ W from W.zero_mem)
      let _ : Field (ρ.intertwiners ⊤) := he.toField
      let u : ρ.ScalarUnit := Units.mk0 ⟨T,ht⟩ (fun h => hz (congrArg Subtype.val h))
      have hx : ρ.enriched.act (1,u⁻¹) = T := by
        change ρ.act 1 * (u⁻¹⁻¹).val.val = T
        rw [inv_inv,ρ.act_one_op,one_mul]
        rfl
      rw [← hx]
      exact hw _ ⟨U.one_mem,Subgroup.mem_top _⟩
    · have hx : ρ.enriched.act (g.val,1) = ρ.act g.val := by
        change ρ.act g.val * ((1 : ρ.ScalarUnit)⁻¹).val.val = _
        rw [inv_one]
        exact mul_one _
      dsimp only
      rw [← hx]
      exact hw _ ⟨g.property,Subgroup.mem_top _⟩
  | algebraMap a => exact fun v hv => W.smul_mem a hv
  | add T S _ _ ih jh => exact fun v hv => W.add_mem (ih v hv) (jh v hv)
  | mul T S _ _ ih jh => exact fun v hv => ih _ (jh v hv)

end GI.FiniteAlgebra.LinearRight
