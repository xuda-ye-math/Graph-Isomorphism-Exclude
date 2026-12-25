module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Relax
public import GIReduce.Auxiliary.Common.Window
public import GIReduce.Auxiliary.Residue.Coordinates

@[expose] public section

/-!
# Spanning rows for the radical relaxation

Products of spanning rows of the ambient algebra with spanning rows of the
radical of a subalgebra span the radical left ideal. The radical algebra is
the right stabilizer of this span. The radical vanishes exactly when the
computed semisimple quotient has the full dimension.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M] (E : Subalgebra F M)

/-- Products of ambient rows with rows of the subalgebra. -/
def idealRows (g : List M) (r : List E) : List M :=
  (g ×ˢ r.map E.val).map fun z => z.1 * z.2

theorem idealRows_span (g : List M) (r : List E) (hg : rowSpan F g = ⊤)
    (hr : rowSpan F r = (Ring.jacobson E).restrictScalars F) :
    rowSpan F (idealRows E g r) = (radicalIdeal E).restrictScalars F := by
  have jac : ∀ j ∈ r, j ∈ Ring.jacobson E := fun j hj => by
    have h := row_mem (K := F) hj
    rw [hr] at h
    exact h
  have claim : ∀ (m : M) (j : E), j ∈ Ring.jacobson E →
      m * (j : M) ∈ rowSpan F (idealRows E g r) := by
    intro m j hj
    have hm : m ∈ rowSpan F g := hg ▸ Submodule.mem_top
    have hj' : j ∈ rowSpan F r := by
      rw [hr]
      exact hj
    refine Submodule.span_induction
      (p := fun u _ => u * (j : M) ∈ rowSpan F (idealRows E g r)) ?_ ?_ ?_ ?_ hm
    · intro u hu
      refine Submodule.span_induction
        (p := fun (v : E) _ => u * (v : M) ∈ rowSpan F (idealRows E g r)) ?_ ?_ ?_ ?_ hj'
      · intro v hv
        exact Submodule.subset_span (List.mem_map.mpr ⟨(u, (v : M)),
          List.mem_product.mpr ⟨hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩, rfl⟩)
      · rw [ZeroMemClass.coe_zero, mul_zero]
        exact Submodule.zero_mem _
      · intro v₁ v₂ _ _ h₁ h₂
        rw [Subalgebra.coe_add, mul_add]
        exact Submodule.add_mem _ h₁ h₂
      · intro a v _ hv
        rw [Subalgebra.coe_smul, mul_smul_comm]
        exact Submodule.smul_mem _ a hv
    · rw [zero_mul]
      exact Submodule.zero_mem _
    · intro u₁ u₂ _ _ h₁ h₂
      rw [add_mul]
      exact Submodule.add_mem _ h₁ h₂
    · intro a u _ hu
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ a hu
  apply le_antisymm
  · rw [rowSpan, Submodule.span_le]
    intro x hx
    obtain ⟨⟨m, j⟩, hmj, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j', hj', rfl⟩ := List.mem_map.mp (List.mem_product.mp hmj).2
    exact Ideal.mul_mem_left _ m (subset_radicalIdeal E (jac j' hj'))
  · intro x hx
    have closed : ∀ (c a : M), a ∈ rowSpan F (idealRows E g r) →
        c * a ∈ rowSpan F (idealRows E g r) := by
      intro c a ha
      refine Submodule.span_induction
        (p := fun u _ => c * u ∈ rowSpan F (idealRows E g r)) ?_ ?_ ?_ ?_ ha
      · intro u hu
        obtain ⟨⟨m, j⟩, hmj, rfl⟩ := List.mem_map.mp hu
        obtain ⟨j', hj', rfl⟩ := List.mem_map.mp (List.mem_product.mp hmj).2
        rw [← mul_assoc]
        exact claim _ j' (jac j' hj')
      · rw [mul_zero]
        exact Submodule.zero_mem _
      · intro u₁ u₂ _ _ h₁ h₂
        rw [mul_add]
        exact Submodule.add_mem _ h₁ h₂
      · intro a u _ hu
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ a hu
    have hx' : x ∈ radicalIdeal E := hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      have h1 := claim 1 j hj
      rwa [one_mul] at h1
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ (ha ‹_›) (hb ‹_›)
    | smul c a _ ha => exact closed c a (ha ‹_›)

theorem preserving_radicalIdeal :
    preserving M ((radicalIdeal E).restrictScalars F) = radicalAlgebra E := by
  ext a
  exact ⟨fun h l hl => h l hl, fun h l hl => h l hl⟩

variable [DecidableEq F] {m : ℕ} (b : Basis (Fin m) F M)
    {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)

/-- The radical vanishes exactly when the semisimple quotient has full dimension. -/
theorem jacobson_eq_bot_iff :
    Ring.jacobson M = ⊥ ↔ (Computed.semisimple b d).1 = m := by
  let := Module.Finite.of_basis b
  let f := (Ideal.Quotient.mkₐ F (Ring.jacobson M)).toLinearMap
  have hq := (finrank_eq_card_basis (Computed.semisimple b d).2).trans (Fintype.card_fin _)
  have hm := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have sur : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective F (Ring.jacobson M))
  have rn := LinearMap.finrank_range_add_finrank_ker f
  rw [sur, finrank_top, hq, hm] at rn
  have ker : ∀ x, x ∈ LinearMap.ker f ↔ x ∈ Ring.jacobson M := fun x =>
    Ideal.Quotient.eq_zero_iff_mem
  constructor
  · intro h
    have z : LinearMap.ker f = ⊥ := eq_bot_iff.mpr fun x hx => by
      have hx' := (ker x).mp hx
      rw [h] at hx'
      exact hx'
    rw [z, finrank_bot] at rn
    omega
  · intro h
    have z : finrank F (LinearMap.ker f) = 0 := by omega
    have z' := Submodule.finrank_eq_zero.mp z
    refine eq_bot_iff.mpr fun x hx => ?_
    have hx' := (ker x).mpr hx
    rw [z'] at hx'
    exact hx'

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
