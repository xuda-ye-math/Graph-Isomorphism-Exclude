module

public import GIReduce.Bound.LogSquared.ScalarTable.Question

@[expose] public section

/-!
# Why the lifted diagonal gives every exact table solution

Equality after projection gives the same outer permutation. At each
coordinate the discrepancy then lies in the invisible subgroup, which
preserves every nonempty entry on the left.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ScalarTable
open GI.Faithful GI.Tables GI.Vector.Homogeneous.Terminal
open GI.LogSquared.Wide.Change
variable {G L : Type} [Group G] [Group L] {k s d n : ℕ}
    {R : Numbered k s G} {μ : G →* L} (H : Hint d R μ)
    {t : Tables.Input G} (a : t.Assignment) (hp : 1 ≤ t.rows) (hd : t.rows ≤ d)

variable (hv : Visible μ t)

def quotient (n : ℕ) :=
  (Wreath.map (Fin n) H.cover.project).comp (encode R n)

include hv in
theorem saturated :
    quotient H t.rows ⁻¹' (quotient H t.rows '' a.coset.solutions) = a.coset.solutions := by
  apply Set.Subset.antisymm _ (Set.subset_preimage_image _ _)
  rintro x ⟨y,hy,he⟩
  have ho := congrArg Wreath.outer he
  change y.outer = x.outer at ho
  rw [a.coset_iff t.compatible.ternary] at hy ⊢
  intro i
  have hr : μ (y.base i) = μ (x.base i) := by
    rw [← H.decode_project,← H.decode_project]
    exact congrArg H.decode (congrFun (congrArg Wreath.base he) i)
  have ht := hy i
  rw [ho] at ht
  simp only [entries,Tables.Input.grid] at ht ⊢
  cases h : t.cell i (x.outer⁻¹ i) with
  | none =>
    rw [h] at ht
    exact ht.elim
  | some z =>
    rw [h] at ht
    have hk : x.base i * (y.base i)⁻¹ ∈ μ.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,hr,mul_inv_cancel]
    have hl := (listGroup z.generators).mul_mem (hv.stable _ _ _ h hk)
      (show y.base i * z.rep⁻¹ ∈ listGroup z.generators from ht)
    rw [← mul_assoc,inv_mul_cancel_right] at hl
    exact hl

variable (z : (question H a hp hd).Reply)

include hv in
theorem restored (hz : (question H a hp hd).Exact z) :
    (GeneratorCoset.interpret (restore H a hp hd z)).solutions =
      (common R t).solutions ∩ a.coset.solutions := by
  have he := back_exact (encode R t.rows) (Wreath.map (Fin t.rows) H.cover.project)
    (invisibleRows H t.rows) (rows_exact H _) (common R t) a.coset
    (Wreath.numbered _ R.action) (question H a hp hd).faithful
    (Wreath.numbered_injective _ _ R.injective) (question H a hp hd).faithful_injective z hz
  exact he.trans (congrArg ((common R t).solutions ∩ ·) (saturated H a hv))

def extract : Answer G := Tables.shrink R
  ((Tables.Input.Assignment.readBase R t hp).pullAnswer 1 (restore H a hp hd z))

include hv in
theorem extracted (hz : (question H a hp hd).Exact z) : t.Good s (extract H a hp hd z) := by
  have he := restored H a hp hd hv z hz
  have hs := he.le.trans Set.inter_subset_left
  rw [common,GeneratorCoset.project_correct] at hs
  apply Tables.shrink_good
  refine ((Tables.Input.Assignment.readBase R t hp).pullAnswer_exact 1 _ hs).trans ?_
  ext g
  change g ∈ (Tables.Input.whole R).solutions ∧ Tables.diagonal t.action g ∈
    (GeneratorCoset.interpret (restore H a hp hd z)).solutions ↔ _
  rw [he]
  have hm : Tables.diagonal t.action g ∈ (common R t).solutions := by
    rw [common,GeneratorCoset.project_correct]
    exact ⟨g,Tables.Input.whole_mem R g,rfl⟩
  exact ⟨fun h => (a.diagonal_iff g).mp h.2.2,
    fun h => ⟨Tables.Input.whole_mem R g,hm,(a.diagonal_iff g).mpr h⟩⟩

end GI.LogSquared.ScalarTable
