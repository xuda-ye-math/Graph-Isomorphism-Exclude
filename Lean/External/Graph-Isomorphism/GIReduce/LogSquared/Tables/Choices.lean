module

public import GIReduce.LogSquared.Tables.Names

@[expose] public section

/-!
# Enumerating only subsets of factor names

The row set itself is never passed to the powerset enumeration.
The bounds count the candidate lists before removal of repeated orbits.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L X Y : Type} [Group G] [Group L] {n : ℕ}
    {ρ : RightAction G (Fin n)}

namespace Flags
variable {k j : ℕ} (τ : RightAction G (Fin k))

def select (l : List X) (p : X → Prop) [DecidablePred p] : List {x // p x} :=
  (l.filter (fun x => decide (p x))).attachWith p
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

theorem selected (l : List X) (p : X → Prop) [DecidablePred p] (x : {x // p x})
    (h : x.val ∈ l) : x ∈ select l p := by
  simp [select,h,x.property]

theorem select_le (l : List X) (p : X → Prop) [DecidablePred p] :
    (select l p).length ≤ l.length := by
  rw [select,List.length_attachWith]
  exact List.length_filter_le _ _

def names (k j : ℕ) : List (Name k j) :=
  select (Subset.choices (List.finRange k) j) (fun I => I.card = j)

theorem names_all (I : Name k j) : I ∈ names k j := by
  apply selected
  exact (Subset.mem_choices _ List.mem_finRange).mpr I.property.le

theorem names_bound (k j : ℕ) : (names k j).length ≤ 2^k := by
  apply (select_le _ _).trans
  rw [← List.toFinset_card_of_nodup (Subset.choices_nodup (List.nodup_finRange k) j)]
  exact (Finset.card_le_univ _).trans (by rw [Fintype.card_finset,Fintype.card_fin])

def marks (k j : ℕ) : List (Mark k j) :=
  select (names k (j+1) ×ˢ List.finRange k) (fun p => p.2 ∈ p.1.val)

theorem marks_all (z : Mark k j) : z ∈ marks k j := by
  apply selected
  exact List.mem_product.mpr ⟨names_all _,List.mem_finRange _⟩

theorem marks_bound (k j : ℕ) : (marks k j).length ≤ 2^k*k := by
  apply (select_le _ _).trans
  rw [List.length_product,List.length_finRange]
  exact Nat.mul_le_mul_right k (names_bound _ _)

end Flags
end GI.LogSquared.Star
