module

public import GITheory.Vector.Selection.Layer

@[expose] public section

/-!
# The sum of child counts in a primitive layer

A parent has at least two children. The disjoint union of the numbered
children is in bijection with the input layer, so each step halves the
number of labels.
-/

namespace GI.Selection

open GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq X] {ρ : RightAction G X}

open GI.Tables

variable {n m : ℕ} {α : RightAction G (Fin n)} {β : RightAction G (Fin m)}
  (p : Layer α β)

def location (a : Σ i, (p.children i).Index) : Fin n := (p.children a.1).atRow a.2

theorem location_bijective : Function.Bijective (location p) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ e
    change (p.children i).atRow x = (p.children j).atRow y at e
    have hij := congrArg p.parent e
    rw [p.parent_at,p.parent_at] at hij
    subst j
    rw [(p.children i).injective e]
  · intro i
    obtain ⟨k,hk⟩ := p.child_index _ (rfl : p.parent i = p.parent i)
    exact ⟨⟨_,k⟩,hk⟩

theorem layer_sum : (∑ i, (p.children i).points.length) = n := by
  have h := Fintype.card_congr (Equiv.ofBijective _ (location_bijective p))
  simpa only [Fintype.card_sigma,Roster.Index,Fintype.card_fin] using h

theorem layer_halves (hp : ∀ i, (p.children i).action.Primitive) : 2*m ≤ n := by
  have h : ∀ i, 2 ≤ (p.children i).points.length :=
    fun i => Fin.nontrivial_iff_two_le.mp (hp i).nontrivial
  have hs := (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans_eq (layer_sum p)
  simpa [Nat.mul_comm] using hs

omit [DecidableEq X] in
theorem labels_weight (a : Labels ρ α) : weight (a.parents p) = n := by
  rw [weight,Labels.parents,List.map_map,← List.ofFn_eq_map,List.sum_ofFn]
  exact layer_sum p

omit [DecidableEq X] in
theorem weight_append (l r : List (Site ρ)) : weight (l ++ r) = weight l + weight r := by
  rw [weight,weight,weight,List.map_append,List.sum_append]

end GI.Selection
