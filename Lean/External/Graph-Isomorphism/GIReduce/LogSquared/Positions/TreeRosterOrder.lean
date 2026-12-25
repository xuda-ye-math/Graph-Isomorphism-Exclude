module

public import GIReduce.LogSquared.Positions.TreeTargets
public import GIReduce.LogSquared.Positions.TreeIndexList

@[expose] public section

/-!
# Dropping admissibility proofs preserves a sublist of the original frame product
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {G I : Type} [Group G] [DecidableEq I] [Fintype I] {A : Named G I}
    (D : A.Catalogue) (B : Finset I) (t k : ℕ)

def forgetRow (x : Index A B t k) := x.val

theorem forget_order :
    ((indexList D B t k).map (forgetRow B t k)).Sublist (D.rows t k) := by
  have he : (indexList D B t k).map (forgetRow B t k) = selected D B t k :=
    (List.attachWith_map_val (f := id) _).trans (List.map_id _)
  rw [he]
  exact List.filter_sublist

theorem product_order {X Y : Type} (f : X → Y) (l : List X) (r : List Y)
    (h : (l.map f).Sublist r) :
    ((l ×ˢ l).map (fun z => (f z.1,f z.2))).Sublist (r ×ˢ r) := by
  have he : (l ×ˢ l).map (fun z => (f z.1,f z.2)) = (l.map f) ×ˢ (l.map f) := by
    change (List.product l l).map _ = List.product _ _
    simp only [List.product,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  rw [he]
  exact (List.Sublist.flatMap_right (l.map f) (g := fun a => r.map (Prod.mk a))
    (fun a _ => h.map (Prod.mk a))).trans (h.flatMap _)

end Batch

end Mixed
end GI.LogSquared.Positions
end

