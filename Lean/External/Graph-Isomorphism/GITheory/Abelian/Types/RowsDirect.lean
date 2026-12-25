module

public import GITheory.Abelian.Types.RowsProduct
public import GITheory.Abelian.Preliminary.Input

@[expose] public section

/-!
# Direct preliminary hypotheses for an arbitrary compatible table

The simultaneous image covers all coordinates. For any successful lift
the denoted second source is independent. Its entire preimage in the
synchronized group is exactly the solution coset.
-/

namespace GI.Abelian.Types.Projection.Rows.Factors

variable {G Q I : Type*} [Group G] [Group Q] {H : Subgroup G}
    {p : Projection H Q} {S : p.Rows I}
    [H.Normal] {K : I → Type*} [∀ i, Group (K i)] (D : S.Factors K)

open GI.Abelian.Preliminary

theorem covers : Covers D.top D.product D.original.range := by
  intro i u
  obtain ⟨g,hg⟩ := D.onto i u
  exact ⟨D.insert (fun _ => g),⟨g.val,(D.constant g).symm⟩,
    (D.product_insert _ i).trans hg⟩

variable {w : S.group} (hw : w ∈ S.solutions)

def second := (S.source hw).map D.denote

theorem full_source : (D.second hw).comap D.denote = S.source hw := by
  rw [second,Subgroup.comap_map_eq,D.denote_kernel,sup_eq_left.mpr (D.silent_source hw)]

theorem source_iff (z : S.group) : D.denote z ∈ D.second hw ↔ z * w ∈ S.solutions :=
  SetLike.ext_iff.mp (D.full_source hw) z

theorem source_lift (z : D.top.ker) (hz : z.val ∈ D.second hw) :
    ∃ f : I → H, S.separately f ∈ S.source hw ∧ D.insert f = z := by
  obtain ⟨f,rfl⟩ := D.insert_onto z
  exact ⟨f,(D.source_iff hw (S.separately f)).mp hz,rfl⟩

theorem independent : Independent D.top D.product (D.second hw) := by
  intro z h
  have hl (i : I) : ∃ f : I → H, S.separately f ∈ S.source hw ∧
      D.product (D.insert f) i = D.product z i := by
    obtain ⟨y,hy,he⟩ := h i
    obtain ⟨f,hf,rfl⟩ := D.source_lift hw y hy
    exact ⟨f,hf,he⟩
  choose f hf he using hl
  let k := fun i => f i i
  have hk : D.insert k = z := by
    apply D.product.injective
    funext i
    exact (D.product_insert k i).trans ((D.product_insert (f i) i).symm.trans (he i))
  rw [← hk]
  exact ⟨S.separately k,(S.source_iff hw k).mpr
    (fun i => (S.source_iff hw (f i)).mp (hf i) i),rfl⟩

theorem full_preimage : D.denote ⁻¹' RightSet (D.second hw) (D.denote w) = S.solutions := by
  ext z
  rw [Set.mem_preimage,mem_rightSet,← map_inv,← map_mul,D.source_iff,inv_mul_cancel_right]

theorem projected_coset : RightSet (D.second hw) (D.denote w) = D.denote '' S.solutions := by
  rw [← D.full_preimage hw,Set.image_preimage_eq _ D.denote_onto]

end GI.Abelian.Types.Projection.Rows.Factors
