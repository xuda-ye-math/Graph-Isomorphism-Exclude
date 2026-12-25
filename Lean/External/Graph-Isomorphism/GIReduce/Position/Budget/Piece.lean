module

public import GIReduce.Position.Budget.Kernel
public import GIReduce.Position.Budget.Plan

@[expose] public section

/-!
# Combining one target coset and a saved complement answer

The first coordinates are in a left coset of the target subgroup.
When the representative carries the source to that target, the same
set is a right coset of the source subgroup. This orientation matches
the generator convention used by the table reduction.
-/

namespace GI.Position.BudgetTest

open Batches.Context.Corrections GI.FiniteAlgebra.Transport

universe v
variable {S T : Type*} [Group S] [Group T] {A X : Type v} [Group A]
  (f : S →* Wreath A X) (i j : Row X)

theorem left_right {a : S} (ha : (action f).act i a = j) (g : S) :
    g*a⁻¹ ∈ kernel f i ↔ a⁻¹*g ∈ kernel f j := by
  constructor
  · intro h
    simpa only [ha,mul_assoc,inv_mul_cancel,mul_one] using carry f h a
  · intro h
    have e := ((action f).act_eq_iff _ _ _).mp ha
    simpa only [e,inv_inv,← mul_assoc,mul_inv_cancel,one_mul] using carry f h a⁻¹

theorem moves {a g : S} (ha : (action f).act i a = j) (h : a⁻¹*g ∈ kernel f j) :
    (action f).act i g = j := by
  have hs := kernel_fixes f ((left_right f i j ha g).mpr h)
  rw [RightAction.act_mul] at hs
  exact (((action f).act_eq_iff _ _ _).mpr hs).symm.trans ha

theorem representative_moves {a g : S} (hg : (action f).act i g = j)
    (h : a⁻¹*g ∈ kernel f j) : (action f).act i a = j :=
  moves f i j hg (by simpa using (kernel f j).inv_mem h)

def attach (b : List S) (a : S) (q : Option (GeneratorCoset T)) :
    Option (GeneratorCoset (S × T)) :=
  q.map fun c => ⟨productGenerators b c.generators,(a,c.rep)⟩

theorem attach_iff (b : List S) (a : S) (q : Option (GeneratorCoset T)) (g : S) (v : T) :
    (g,v) ∈ answers (attach b a q) ↔ g*a⁻¹ ∈ listGroup b ∧ v ∈ answers q := by
  cases q with
  | none => exact iff_false_intro (fun h => h) |>.trans (iff_false_intro (fun h => h.2)).symm
  | some c =>
    change (g,v) * (a,c.rep)⁻¹ ∈ listGroup (productGenerators b c.generators) ↔ _
    rw [listGroup_product]
    rfl

variable [DecidableEq X]

def piece (b : List S) (r : Record X S T) :=
  if r.1.1 = j ∧ (action f).act i r.1.2 = j then attach b r.1.2 r.2 else none

theorem piece_iff (b : List S) (hb : listGroup b = kernel f i) (r : Record X S T)
    (g : S) (v : T) :
    (g,v) ∈ answers (piece f i j b r) ↔
      (action f).act i g = j ∧ r.1.1 = j ∧ r.1.2⁻¹*g ∈ kernel f j ∧ v ∈ answers r.2 := by
  unfold piece
  split
  · rename_i h
    rw [attach_iff,hb,left_right f i j h.2]
    exact ⟨fun p => ⟨moves f i j h.2 p.1,h.1,p⟩,fun p => p.2.2⟩
  · rename_i h
    exact ⟨fun he => False.elim he,fun e => False.elim
      (h ⟨e.2.1,representative_moves f i j e.1 e.2.2.1⟩)⟩

end GI.Position.BudgetTest
