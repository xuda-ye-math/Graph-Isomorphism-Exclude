module

public import GITheory.Position.Batches.Mixed.Letters
public import GITheory.Bound.Intersection.WreathGenerators
public import Mathlib.GroupTheory.SpecificGroups.Alternating

@[expose] public section

/-!
# Small generator lists on a listed color class

All swaps generate a symmetric factor. All ordered nondegenerate
triples generate an alternating factor. Degenerate triples contribute
the identity and can be kept when counting the list length.
-/

namespace GI.Position.Batches.Mixed.Roster

open Equiv

variable {X : Type} [Fintype X] [DecidableEq X] (xs : List X)

def swaps := xs.flatMap fun x => xs.map (swap x)

omit [Fintype X] in
theorem swaps_length : (swaps xs).length = xs.length^2 := by
  simp [swaps,List.length_flatMap,List.map_const',List.sum_replicate,sq]

theorem swaps_top (h : ∀ x, x ∈ xs) : listGroup (swaps xs) = ⊤ := by
  apply top_unique
  intro g _
  induction g using Perm.swap_induction_on with
  | one => exact Subgroup.one_mem _
  | swap_mul g a b _ ih =>
    exact Subgroup.mul_mem _ (Subgroup.subset_closure
      (List.mem_flatMap.mpr ⟨a,h a,List.mem_map.mpr ⟨b,h b,rfl⟩⟩)) (ih (Subgroup.mem_top _))

def cycle (a b c : X) : alternatingGroup X :=
  if h : a ≠ b ∧ a ≠ c ∧ b ≠ c then
    ⟨_,(Perm.isThreeCycle_swap_mul_swap_same h.1 h.2.1 h.2.2).mem_alternatingGroup⟩
  else 1

def cycles := xs.flatMap fun a => xs.flatMap fun b => xs.map (cycle a b)

theorem cycles_length : (cycles xs).length = xs.length^3 := by
  simp [cycles,List.length_flatMap,List.map_const',List.sum_replicate,pow_succ,mul_assoc]

theorem cycles_top (h : ∀ x, x ∈ xs) : listGroup (cycles xs) = ⊤ := by
  apply top_unique
  rw [← alternatingGroup.closure_isThreeCycles_eq_top,Subgroup.closure_le]
  intro g hg
  have ht : g.val.IsThreeCycle := hg
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < g.val.support.card by rw [ht.card_support]; decide)
  have he := ht.eq_swap_mul_swap_iff_mem_support.mpr ha
  have h₁ := Perm.mem_support.mp ha
  have h₂ := Perm.mem_support.mp (Perm.apply_mem_support.mpr ha)
  have h₃ : a ≠ g.val (g.val a) := by
    intro hh
    apply ht.ne_one
    exact he.trans (by rw [← hh,swap_comm a (g.val a),swap_mul_self])
  have hx : cycle (g.val a) a (g.val (g.val a)) = g := by
    rw [cycle,dite_eq_left ⟨h₁,h₂.symm,h₃⟩]
    exact Subtype.ext ((congrArg (· * swap (g.val a) (g.val (g.val a)))
      (swap_comm (g.val a) a)).trans he.symm)
  exact Subgroup.subset_closure (List.mem_flatMap.mpr
    ⟨_,h (g.val a),List.mem_flatMap.mpr ⟨_,h a,List.mem_map.mpr ⟨_,h _,hx⟩⟩⟩)

end GI.Position.Batches.Mixed.Roster
