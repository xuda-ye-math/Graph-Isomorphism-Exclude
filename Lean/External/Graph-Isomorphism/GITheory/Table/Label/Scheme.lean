module

public import GITheory.Table.Label.Area
public import GITheory.Table.Layer

@[expose] public section

/-!
# A subgroup description of sparse label recursion

The data depend on the group and the labels, independently of the table
entries or their answers. The lower subgroup identifies labels. The
upper subgroup describes their common restriction. Interior nodes
specify either an intermediate group or the transversal for a smaller
one. At a terminal, the image of a single point identifies the label
among rows with that common restriction.
-/

namespace GI.Tables.Label

variable {H : Type} [Group H] {M K P Q : Subgroup H}

structure Point (M K : Subgroup H) where
  size : ℕ
  action : RightAction H (Fin size)
  atPoint : Fin size
  fixed : M ≤ action.stabilizer atPoint
  detect : K ⊓ action.stabilizer atPoint ≤ M
  clusters : ℕ
  outer : RightAction H (Fin clusters)
  layer : Layer action outer

structure Name (M : Subgroup H) where
  gens : List H
  generated : listGroup gens = M

structure Refinement (M K P Q : Subgroup H) where
  lower : Name P
  upper : Name Q
  reps : List H
  valid : Reps P M reps
  le : M ≤ K
  next : P ≤ Q
  reach : Reaches M K Q

inductive Scheme (H : Type) [Group H] : Subgroup H → Subgroup H → Type where
  | point {M K : Subgroup H} (p : Point M K) : Scheme H M K
  | group {M N K : Subgroup H} (n : Name N) (le : M ≤ N) (low : Scheme H M N) (high : Scheme H N K) :
      Scheme H M K
  | refine {M K P Q : Subgroup H} (e : Refinement M K P Q) (child : Scheme H P Q) : Scheme H M K

namespace Scheme

def nodes : {M K : Subgroup H} → Scheme H M K → ℕ
  | _, _, .point _ => 1
  | _, _, .group _ _ low high => 1 + (low.nodes + high.nodes)
  | _, _, .refine e child => 1 + e.reps.length ^ 2 * child.nodes

def expansion : {M K : Subgroup H} → Scheme H M K → ℕ
  | _, _, .point _ => 1
  | _, _, .group _ _ low high => max low.expansion high.expansion
  | _, _, .refine e child => e.reps.length * child.expansion

variable (D : Scheme H M K)

theorem nodes_pos : 1 ≤ D.nodes := by
  cases D with
  | point => exact le_rfl
  | group => exact Nat.le_add_right _ _
  | refine => exact Nat.le_add_right _ _

theorem expansion_pos : 1 ≤ D.expansion := by
  induction D with
  | point => exact le_rfl
  | group _ _ _ _ ih _ => exact ih.trans (le_max_left _ _)
  | refine e _ ih => exact Nat.mul_pos e.valid.positive ih

/-- A visit has an active cardinality and a remaining multiplicative
budget. The latter can be a power of two, but need not be. -/
inductive Fits : {M K : Subgroup H} → Scheme H M K → ℕ → ℕ → Prop
  | point {M K : Subgroup H} (p : Point M K) {a b} (ha : 1 ≤ a) (hb : 1 ≤ b) : Fits (.point p) a b
  | group {M N K : Subgroup H} (n : Name N) (le : M ≤ N) {l : Scheme H M N} {r : Scheme H N K}
      {a c b} (hl : Fits l a b) (hr : Fits r c b) : Fits (.group n le l r) (a + c) b
  | refine {M K P Q : Subgroup H} (e : Refinement M K P Q) {child : Scheme H P Q} {a b t}
      (proper : 2 ≤ e.reps.length) (pay : e.reps.length * t ≤ b)
      (hc : Fits child a t) : Fits (.refine e child) a b

end Scheme

end GI.Tables.Label
