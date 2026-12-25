module

public import GIReduce.Position.Batches.Mixed.Trace

@[expose] public section

/-!
# Summing actual work over recursive nodes

A weight can count nodes, requests, or any separately bounded local
quantity. The child list is the list extracted from the executed
dialogue. All descendants count with multiplicity, including duplicates
of the same request. The branching factor uses only vector requests.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Recipe

open Module

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ}
  [Group G] [DecidableEq ι] [Field F] [Fintype P] [DecidableEq P]
  [DecidableEq G] [DecidableEq F] [Finite G] [Finite F]
  (r : Recipe.{u} G ι P F t) (ops : Operations.{u} P F)
  {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
  (ht : 0 < t) (weight : BoundedNode.{u} G ι P F t → ℕ)

def total (z : BoundedNode.{u} G ι P F t) : ℕ :=
  weight z + ((r.children ops e ht z).attach.map (fun w => total w.val)).sum
termination_by z.val.degree
decreasing_by exact r.smaller_degree ops e ht _ _ w.property

variable (z : BoundedNode.{u} G ι P F t)

theorem no_children (h : z.val.degree = 0) : r.children ops e ht z = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hw
  exact Nat.not_lt_zero _ (h ▸ r.smaller_degree ops e ht z w hw : w.val.degree < 0)

theorem total_leaf (h : z.val.degree = 0) : r.total ops e ht weight z = weight z := by
  rw [total,r.no_children ops e ht z h]
  simp

structure Limits (r : Recipe.{u} G ι P F t) (ops : Operations.{u} P F)
    (e : Basis (Fin k) (ZMod c) F) (ht : 0 < t)
    (good : BoundedNode.{u} G ι P F t → Prop) (b M : ℕ) : Prop where
  inherit : ∀ z, good z → ∀ w ∈ r.children ops e ht z, good w
  drop : ∀ z, good z → ∀ w ∈ r.children ops e ht z,
    w.val.degree + min z.val.degree b ≤ z.val.degree
  branches : ∀ z, good z → (r.children ops e ht z).length ≤ M

variable {good : BoundedNode.{u} G ι P F t → Prop} {b M C : ℕ}

theorem total_bound (limits : r.Limits ops e ht good b M)
    (hw : ∀ w, good w → weight w ≤ C) (hz : good z)
    (d : ℕ) (hd : z.val.degree ≤ b*d) :
    r.total ops e ht weight z ≤ (M+1)^d*C := by
  induction d generalizing z with
  | zero =>
    rw [Nat.mul_zero] at hd
    rw [total_leaf _ _ _ _ _ _ (Nat.eq_zero_of_le_zero hd),pow_zero,one_mul]
    exact hw z hz
  | succ d ih =>
    have step (w) (h : w ∈ r.children ops e ht z) : w.val.degree ≤ b*d := by
      have h₁ := limits.drop z hz w h
      rw [Nat.mul_succ] at hd
      omega
    rw [total]
    have hs : ∀ n ∈ (r.children ops e ht z).attach.map
        (fun w => r.total ops e ht weight w.val), n ≤ (M+1)^d*C := by
      intro n hn
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hn
      exact ih w.val (limits.inherit z hz _ w.property) (step _ w.property)
    have hh := List.sum_le_length_nsmul _ _ hs
    rw [List.length_map,List.length_attach,smul_eq_mul] at hh
    refine (Nat.add_le_add (hw z hz)
      (hh.trans (Nat.mul_le_mul_right _ (limits.branches z hz)))).trans ?_
    rw [pow_succ',add_mul,one_mul,add_mul,mul_assoc,Nat.add_comm C]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _
      (Nat.pow_pos (Nat.succ_pos _) : 0 < (M+1)^d)) _

def nodes := r.total ops e ht (fun _ => 1) z

theorem nodes_bound (limits : r.Limits ops e ht good b M) (hz : good z)
    (d : ℕ) (hd : z.val.degree ≤ b*d) : r.nodes ops e ht z ≤ (M+1)^d := by
  simpa only [nodes,mul_one] using r.total_bound ops e ht (fun _ => 1) z limits
    (C := 1) (fun _ _ => le_rfl) hz d hd

end GI.Position.Batches.Mixed.Recipe
