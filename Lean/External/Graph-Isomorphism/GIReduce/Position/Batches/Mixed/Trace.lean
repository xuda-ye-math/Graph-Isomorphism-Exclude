module

public import GIReduce.Position.Batches.Mixed.Seeds

@[expose] public section

/-!
# Recursive edges taken by the solver

Run the same certified dialogue with the same recursive service as the
solver. The extracted list includes one occurrence for each visited
recursive question, counting duplicates. Other requests do not produce
children.
-/

noncomputable section

namespace GI.Position.Batches.Mixed

open Module Tables

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ}
  [Group G] [DecidableEq ι] [Field F]

abbrev BoundedNode (G : Type) (ι : Type v) (P : Type) (F : Type w) (t : ℕ)
    [Group G] [DecidableEq ι] [Field F] :=
  {N : Node.{u} G ι P F t // N.degree ≤ 2^t}

namespace Recipe

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]
  (r : Recipe.{u} G ι P F t) (ops : Operations.{u} P F)
  {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
  (ht : 0 < t) (z : BoundedNode.{u} G ι P F t)

abbrev Request := Subtype (Allowed (r.cover z.val).p z.val.D z.val.x)

def target : r.Request z → Option (BoundedNode.{u} G ι P F t)
  | ⟨.inl ⟨i,.inl q⟩,h⟩ =>
    some ⟨r.down z.val i q h,(r.decrease z.val i q h).le.trans z.property⟩
  | _ => none

theorem target_present (q : r.Request z) :
    (r.target z q).isSome = (recursive (r.cover z.val).p z.val.D z.val.x q.val).isSome := by
  rcases q with ⟨⟨i,q|q⟩|q,h⟩ <;> rfl

variable [Finite F]

def next : z.val.Next (r.cover z.val) (r.basis z.val (r.cover z.val)) :=
  fun i q h => r.solve ops e ht (r.down z.val i q h) ((r.decrease _ i q h).le.trans z.property)

theorem solve_step : r.solve ops e ht z.val z.property =
    z.val.step (r.cover z.val) ops (r.basis z.val (r.cover z.val)) (r.next ops e ht z)
      e ht z.property :=
  solve.eq_1 _ _ _ _ _ _

def trace : List (r.Request z) :=
  let C := r.cover z.val
  let f := z.val.dispatch C (r.basis z.val C) (r.next ops e ht z)
  (z.val.R.certified C.p z.val.D z.val.hc C.covers e z.val.a z.val.b z.val.x z.val.y).requests f

def children : List (BoundedNode.{u} G ι P F t) :=
  (r.trace ops e ht z).filterMap (r.target z)

theorem children_count {m : ℕ}
    (h : ∀ B ∈ (r.cover z.val).p.points, Presentation.children B.card t ≤ m) :
    (r.children ops e ht z).length ≤ (r.cover z.val).p.points.length^2*m := by
  let C := r.cover z.val
  let f := z.val.dispatch C (r.basis z.val C) (r.next ops e ht z)
  have h₀ := z.val.R.certified_children C.p z.val.D z.val.hc C.covers z.val.x z.val.y f e
    z.val.a z.val.b h
  rw [children,List.length_filterMap_eq_countP]
  rw [List.length_filterMap_eq_countP] at h₀
  refine le_trans ?_ h₀
  apply le_of_eq
  apply List.countP_congr
  intro q _
  rw [r.target_present]
  rfl

theorem trace_count {m : ℕ}
    (h : ∀ B ∈ (r.cover z.val).p.points, Presentation.requests B.card t ≤ m) :
    (r.trace ops e ht z).length ≤ (r.cover z.val).p.points.length^2*m + 2^(20*z.val.degree+7) :=
  z.val.R.certified_count _ _ _ _ _ _
    (z.val.dispatch _ _ (r.next ops e ht z)) e z.val.a z.val.b h

theorem child_mem (w : BoundedNode.{u} G ι P F t) (hw : w ∈ r.children ops e ht z) :
    ∃ (i : (r.cover z.val).p.Index) (q : z.val.Vector (r.cover z.val).p i)
      (h : z.val.Valid (r.cover z.val).p i q), w.val = r.down z.val i q h := by
  obtain ⟨⟨⟨i,q|q⟩|q,h⟩,_,he⟩ := List.mem_filterMap.mp hw
  · exact ⟨i,q,h,congrArg Subtype.val (Option.some.inj he).symm⟩
  · contradiction
  · contradiction

theorem smaller_degree (w : BoundedNode.{u} G ι P F t) (hw : w ∈ r.children ops e ht z) :
    w.val.degree < z.val.degree := by
  obtain ⟨i,q,h,he⟩ := r.child_mem ops e ht z w hw
  rw [he]
  exact r.decrease _ _ _ _

theorem smaller_space (w : BoundedNode.{u} G ι P F t) (hw : w ∈ r.children ops e ht z) :
    w.val.n ≤ z.val.n ∧ w.val.m ≤ w.val.n*w.val.n := by
  obtain ⟨i,q,h,he⟩ := r.child_mem ops e ht z w hw
  rw [he]
  exact z.val.child_size _ _ _ _ _

end Recipe
end GI.Position.Batches.Mixed
