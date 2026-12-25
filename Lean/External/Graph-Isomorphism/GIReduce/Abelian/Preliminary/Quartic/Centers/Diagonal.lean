module

public import GIReduce.Abelian.Preliminary.Quartic.Centers.Components
public import Mathlib.Tactic.Group

@[expose] public section

/-!
# Normality of the diagonal and the residual action

The two components of an aligned pair induce the same conjugation on
the heavy subgroup. The diagonal lies in the test for exact equality.
-/

namespace GI.Abelian.Preliminary.Centers

open Subgroup

variable {G H : Type*} [Group H] [Group G]

theorem agree_conj (E : Subgroup G) [E.Normal]
    (a b x : G) (hc : a * b⁻¹ ∈ centralizer (E : Set G)) (hx : x ∈ E) :
    a * x * a⁻¹ = b * x * b⁻¹ := by
  have he := mem_centralizer_iff.mp hc (b * x * b⁻¹) ((inferInstance : E.Normal).conj_mem _ hx b)
  calc
    _ = (a * b⁻¹) * (b * x * b⁻¹) * (a * b⁻¹)⁻¹ := by group
    _ = _ := by rw [← he,mul_inv_cancel_right]

variable (q : H →* G) (Z : Subgroup G) [Z.Normal] (E : Subgroup G)

theorem normal [E.Normal] (hc : Z ≤ centralizer (E : Set G)) :
    (diag q Z E).Normal := by
  constructor
  intro x hx g
  obtain ⟨he,hv⟩ := (mem_diag q Z E x).mp hx
  have hg := hc ((mem_pairs q Z g.val).mp g.property)
  rw [mem_diag]
  change q (g.val.1 * x.val.1 * (g.val.1)⁻¹) = q (g.val.2 * x.val.2 * (g.val.2)⁻¹) ∧
    q (g.val.1 * x.val.1 * (g.val.1)⁻¹) ∈ E
  simp only [map_mul,map_inv,← he]
  exact ⟨agree_conj E _ _ _ hg hv,(inferInstance : E.Normal).conj_mem _ hv _⟩

theorem diag_le : diag q Z E ≤ (equalPairs q q).comap (pairs q Z).subtype :=
  fun x hx => (mem_diag q Z E x).mp hx |>.1

instance diag_normal [E.Normal] : (diag (MonoidHom.id G) (z E) E).Normal :=
  normal _ _ _ (z_central E)

variable {I Q : Type*} [Group Q] {K : I → Type} [∀ i, Group (K i)] (π : G →* Q)
    (e : π.ker ≃* (∀ i, K i)) (F : ∀ i, Subgroup (K i))
    [∀ i, (F i).Normal]

instance row_normal (i : I) : (rowDiag F i).Normal :=
  diag_normal (F i)

omit [∀ i, (F i).Normal] in
theorem normal_product [(product π e F).Normal] [(product π e (Direct.centers F)).Normal] :
    (diag q (product π e (Direct.centers F)) (product π e F)).Normal :=
  normal _ _ _ (by rw [← center_product]; exact inf_le_right)

theorem normal_rows [(product π e F).Normal] [(product π e (Direct.centers F)).Normal] :
    (product (top π (product π e (Direct.centers F)))
      (decomposition π e F) (rowDiag F)).Normal := by
  rw [product_eq_diag]
  exact normal_product (MonoidHom.id G) _ _ _

end GI.Abelian.Preliminary.Centers
