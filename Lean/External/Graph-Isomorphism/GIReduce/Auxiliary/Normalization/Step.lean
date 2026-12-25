module

public import GIReduce.Auxiliary.Normalization.Expansion
public import GIReduce.Position.Budget.SpanPlan
public import GITheory.Vector.Recursion.Tree

@[expose] public section

/-!
# The restricted procedure and its continuation

Only a direct product in the prescribed degree range is sent to
the procedure. A proper restriction may contain false positives.
It creates a single child, irrespective of its index.
-/

namespace GI.Auxiliary.Normalization

open Equiv GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
  {π : G →* Perm X} {s : ℕ} {f : Frame π s}

open GI.FiniteAlgebra.Transport GI.Position.BudgetTest

inductive Restrict (T : Set G) (x : Path π s)
  | empty (h : x.target T = ∅)
  | full (h : RightSet x.frame.K x.z ⊆ T)
  | proper (l : List G) (z : G) (small : listGroup l < x.frame.K)
      (inside : z ∈ RightSet x.frame.K x.z)
      (covers : x.target T ⊆ RightSet (listGroup l) z)

abbrev Procedure (π : G →* Perm X) (s : ℕ) (T : Set G) :=
  ∀ x : Path π s, x.frame.Normal → Restrict T x

abbrev Selector (π : G →* Perm X) (s : ℕ) :=
  ∀ x : Path π s, Witness x.frame ⊕ PLift x.frame.Normal

inductive Step (T : Set G) (x : Path π s)
  | done (a : Option (GeneratorCoset G)) (exact : answers a = x.target T) (short : Short a)
  | descend (ys : List (Path π s))
      (exact : (⋃ y ∈ ys, y.target T) = x.target T)
      (drop : ∀ y ∈ ys, y.frame.rank < x.frame.rank)
      (bound : ∀ y ∈ ys, ys.length * 2^y.frame.budget ≤ 2^x.frame.budget)

namespace Step

variable {T : Set G} (D : Data π) (x : Path π s)

def branch (b : Witness x.frame) : Step T x := by
  let : Finite G := D.finite
  refine .descend (b.expand D x) ?_ ?_ ?_
  · ext g
    simp only [Set.mem_iUnion,Path.target,Set.mem_inter_iff]
    rw [← b.cover D x g]
    exact ⟨fun ⟨y,hy,ht,hg⟩ => ⟨ht,y,hy,hg⟩,fun ⟨ht,y,hy,hg⟩ => ⟨y,hy,ht,hg⟩⟩
  · intro y hy
    rw [b.common D x y hy]
    exact x.frame.rank_mono _ b.sub b.strict
  · intro y hy
    rw [b.common D x y hy]
    exact (Nat.mul_le_mul_right _ (b.count D x)).trans b.charge

def use (r : Restrict T x) : Step T x := by
  let : Finite G := D.finite
  cases r with
  | empty h => exact .done none h.symm (fun _ e => by contradiction)
  | full h =>
    refine .done (some ⟨x.gens,x.z⟩) ?_ ?_
    · change RightSet (listGroup x.gens) x.z = T ∩ RightSet x.frame.K x.z
      rw [x.top,Set.inter_eq_self_of_subset_right h]
    · rintro a ha
      cases Option.some.inj ha
      exact x.short
  | proper l z hs hi hc =>
    let f := x.frame.restrict (listGroup l) hs.le
    let y := Path.make D f l rfl z
    refine .descend [y] ?_ ?_ ?_
    · simp only [List.mem_singleton,Set.iUnion_iUnion_eq_left]
      refine Set.Subset.antisymm ?_ ?_
      swap
      · intro g hg
        exact ⟨hg.1,hc hg⟩
      rintro g ⟨hg,h⟩
      refine ⟨hg,?_⟩
      change g*z⁻¹ ∈ listGroup l at h
      have hm := x.frame.K.mul_mem (hs.le h) hi
      simpa [mem_rightSet,mul_assoc] using hm
    · intro w hw
      rw [List.mem_singleton.mp hw]
      exact x.frame.rank_lt hs
    · simp [y,Path.make,f,Frame.restrict,Frame.budget]

def choose (a : Selector π s) (r : Procedure π s T) : Step T x :=
  match a x with
  | .inl b => branch D x b
  | .inr h => use D x (r x h.down)

end Step

end GI.Auxiliary.Normalization
