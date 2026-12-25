module

public import GIReduce.Bound.Ordinary.Elementary.Bounds
public import GIReduce.Bound.Ordinary.Elementary.Residual
public import GIReduce.Bound.Ordinary.Elementary.Source

@[expose] public section

/-!
# Adaptive large simple equations

The service sees a simple nonzero subquotient and an explicit embedding
back into the first cover. Its reply has no correctness or length fields.
Each actual request spends its dimension, including repeated requests.
The local fee counts selection, clipping, generator checks and small
affine calls. Arithmetic and bit simulation are separate obligations.
-/

namespace GI.Vector.Affine.Large

open GI.Faithful GI.Faithful.Inflated GI.FiniteAlgebra.Transport

variable {p d k s b : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M N : Frame.{0,0} p P d}

structure Leaf (M : Frame.{0,0} p P d) (k s : ℕ) where
  frame : Frame.{0,0} p P d
  source : M.Source frame
  job : Job frame
  size : frame.Bounds s
  positive : 0 < frame.dimension
  simple : frame.action.Simple
  wide : (d+2+Nat.clog 2 s)^k < frame.bits

abbrev Leaf.Reply (q : Leaf M k s) := q.frame.Raw

def Leaf.Good (q : Leaf M k s) := q.job.Good

def Leaf.mass (q : Leaf M k s) := q.frame.dimension

abbrev Service (M : Frame.{0,0} p P d) (k s : ℕ) :=
  ∀ q : Leaf M k s, q.Reply

abbrev Ask (M : Frame.{0,0} p P d) (k s : ℕ) :=
  Query (fun q : Leaf M k s => q.Reply)

def spent (l : List (Leaf M k s)) := (l.map Leaf.mass).sum

theorem spent_append (l r : List (Leaf M k s)) : spent (l ++ r) = spent l + spent r := by
  rw [spent,spent,spent,List.map_append,List.sum_append]

theorem length_le (l : List (Leaf M k s)) : l.length ≤ spent l := by
  induction l with
  | nil => exact le_rfl
  | cons q l ih =>
    rw [List.length_cons,spent,List.map_cons,List.sum_cons,Nat.add_comm]
    exact Nat.add_le_add q.positive ih

def rate (d s b : ℕ) := (projectedCap d s)^40 + (s^12 + 3) + (projectedCap d (s^2))^b

noncomputable def node (N : Frame.{0,0} p P d) (s : ℕ) := N.cutCharge + (s^12+3)

theorem node_le (h : N.Bounds s) : node N s ≤ rate d s b :=
  (Nat.add_le_add_right h.charge _).trans (Nat.le_add_right _ _)

def budget (d s b m : ℕ) := 2 * max 1 m * rate d s b

theorem two_le (m : ℕ) : rate d s b + rate d s b ≤ budget d s b m := by
  rw [← two_mul,budget]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))

structure Plan (M : Frame.{0,0} p P d) (k s b : ℕ) (x : Job N) where
  tree : Ask M k s N.Clipped
  correct : ∀ f, (∀ q ∈ tree.requests f, q.Good (f q)) → x.Exact (tree.run f)
  mass : ∀ f, spent (tree.requests f) ≤ N.dimension
  work : ∀ f, tree.localCost f + rate d s b ≤ budget d s b N.dimension

namespace Plan

variable {x : Job N} (Y : Plan M k s b x) (f : Service M k s)

theorem calls : (Y.tree.requests f).length ≤ N.dimension :=
  (length_le _).trans (Y.mass f)

end Plan

end GI.Vector.Affine.Large
