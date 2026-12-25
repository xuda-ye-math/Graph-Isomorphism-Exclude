module

public import GIReduce.LogSquared.Positions.Transversals

@[expose] public section

/-!
# The perfect join, all tested rows and all their right transversals
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

open GI.Service
namespace Named
variable {G X I : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
    (A : Named G I) [∀ i, Fintype (A.V i)] [∀ i, DecidableEq (A.V i)]
    [∀ i, Fintype (A.covectors i)] [∀ i, DecidableEq (A.covectors i)]
    (D : Domain G X)
variable [Fintype I] (s : List G) (hs : listGroup s = ⊤)

open GI.LogSquared.Coordinates
variable [DecidableEq I] [∀ i, Finite (A.E i)] (B : A.Catalogue)
    {r : ℕ} (hr : 3 ≤ r) (hw : ∀ i, A.width i ≤ r) (hk : Fintype.card I ≤ 2^r)

include hr hw hk in
theorem frame_search (m : ℕ) :
    listGroup (A.coreList D s hs B r) = A.core r ∧
    (A.coreList D s hs B r).length ≤ Fintype.card X^2 ∧
    (A.core r).Normal ∧
    (B.frames (4*r)).length ≤ 2^(12*r^2) ∧
    (∀ x, x ∈ B.rows r m ↔ A.allowed r m x) ∧
    (∀ x ∈ B.rows r m, RightCosets.Output (A.row x) (A.transversal D s hs r m x)
      (A.rowList D x s) ∧ (A.rowList D x s).length ≤ Fintype.card X^2) ∧
    ((B.rows r m).map fun x => (A.transversal D s hs r m x).length).sum ≤ 2^(Catalogue.rowConstant m*r^2) := by
  have : Finite G := Finite.of_injective _ D.faithful
  have hm := card_le_degree_pow _ D.faithful
  obtain ⟨_,hn,hrow,hframes,hsum⟩ := B.frame_search hw hk m hr _ hm
  have h x hx := A.transverse D s hs hw x ((hrow x).mp hx)
  refine ⟨A.coreList_eq D s hs B r,A.core_size D s hs B r,hn,hframes,hrow,
    fun x hx => ⟨(h x hx).1,A.rowList_bound D x s⟩,?_⟩
  rw [List.map_congr_left (g := fun x => (A.row x).index) (fun x hx => (h x hx).2)]
  exact hsum

end Named

end GI.LogSquared.Positions
end

