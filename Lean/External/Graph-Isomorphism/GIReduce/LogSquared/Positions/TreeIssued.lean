module

public import GIReduce.LogSquared.Positions.TreeRosterOrder

@[expose] public section

/-!
# Each ordered visit lies in the filtered product in its original list order
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {G I : Type} [Group G] [DecidableEq I] [Fintype I] {A : Named G I}
    (D : A.Catalogue) (B : Finset I) (t k : ℕ)

open FrameTree

def eligible : List (Ticket A) :=
  ((D.rows t k ×ˢ D.rows t k).map (Prod.mk B)).filter
    (fun z => decide (tags (A := A) z.2.1 ∪ tags (A := A) z.2.2 ⊆ z.1))

variable {H : Type} [Group H] (W : RightAction H (Index A B t k))
    [DecidableEq (Index A B t k)] (L : Schedule W)

def ticket (u : Index A B t k × H) : Ticket A :=
  (B,u.1.val,(W.act u.1 u.2).val)

theorem issued (he : L.rows = indexList D B t k) :
    (L.asks.map (ticket B t k W)).Sublist (eligible D B t k) := by
  let read := fun z : Index A B t k × Index A B t k => (z.1.val,z.2.val)
  have ha := L.targets.map read
  rw [he] at ha
  have hb := (ha.trans (product_order _ _ _ (forget_order D B t k))).map (Prod.mk B)
  have hc : (L.asks.map (ticket B t k W)).Sublist
      ((D.rows t k ×ˢ D.rows t k).map (Prod.mk B)) := by
    simp only [List.map_map] at hb
    exact hb
  have hf := hc.filter
    (fun z => decide (tags (A := A) z.2.1 ∪ tags (A := A) z.2.2 ⊆ z.1))
  rw [List.filter_eq_self.mpr (by
    intro y hy
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
    exact decide_eq_true (Finset.union_subset z.1.property.2 (W.act z.1 z.2).property.2))] at hf
  exact hf

end Batch

end Mixed
end GI.LogSquared.Positions
end

