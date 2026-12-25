module

public import GIReduce.Position.Batches.Mixed.Execute

@[expose] public section

/-!
# Actual children and work of the computed recursion

Filtering the annotated trace retains exactly the recursive questions.
For each such question we construct the child from the stored basis.
The total satisfies the accounting recurrence on that list, including
each repeated occurrence.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.CoverRule

open Module

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ}
  [Group G] [DecidableEq ι] [Field F] [Fintype P] [DecidableEq P]
  [DecidableEq G] [DecidableEq F] [Finite G] [Finite F]
  (r : CoverRule.{u} G ι P F t) (ops : Operations.{u} P F)
  {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
  (ht : 0 < t) (z : BoundedNode.{u} G ι P F t)

def forget : z.val.Detailed (r z.val) → (recipe r).Request z
  | ⟨.inl ⟨i,.inl q⟩,h⟩ => ⟨.inl ⟨i,.inl q⟩,h.valid⟩
  | ⟨.inl ⟨i,.inr q⟩,_⟩ => ⟨.inl ⟨i,.inr q⟩,trivial⟩
  | ⟨.inr q,_⟩ => ⟨.inr q,trivial⟩

theorem retained :
    (scanned r ops e ht z).map (forget r z) = (recipe r).trace ops e ht z := by
  apply (List.map_injective_iff.mpr Subtype.val_injective)
  rw [List.map_map,← scanned_eq]
  apply List.map_inj_left.mpr
  rintro ⟨⟨i,q|q⟩|q,h⟩ _ <;> rfl

def child : z.val.Detailed (r z.val) → Option (BoundedNode.{u} G ι P F t)
  | ⟨.inl ⟨i,.inl q⟩,h⟩ =>
    some ⟨z.val.child (r z.val).p i q h.valid h.basis,
      (z.val.decreases (r z.val) i).le.trans z.property⟩
  | _ => none

omit [Finite F] in
theorem child_eq :
    child r z = (recipe r).target z ∘ forget r z := by
  funext q
  rcases q with ⟨⟨i,q|q⟩|q,h⟩
  · rw [child,h.standard]
    rfl
  · rfl
  · rfl

def children := (scanned r ops e ht z).filterMap (child r z)

theorem children_eq : children r ops e ht z = (recipe r).children ops e ht z := by
  rw [children,child_eq,← List.filterMap_map,retained]
  rfl

def work : ℕ :=
  let a := (z.val.program (r z.val) e).run (z.val.compute (r z.val) (recurse r ops e ht z))
  (scanned r ops e ht z).length + z.val.finishing ops ht z.property a

theorem work_eq : work r ops e ht z = (recipe r).work ops e ht z := by
  have h := congrArg List.length (retained r ops e ht z)
  rw [List.length_map] at h
  rw [work,h,Node.compute_run,next_eq]
  rfl

def requests := (recipe r).total ops e ht (work r ops e ht) z

theorem accounting : requests r ops e ht z = work r ops e ht z +
    ((children r ops e ht z).map (requests r ops e ht)).sum := by
  rw [requests,Recipe.total,children_eq]
  simp
  rfl

theorem requests_eq :
    requests r ops e ht z = (recipe r).total ops e ht ((recipe r).work ops e ht) z := by
  rw [requests,show work r ops e ht = _ from funext (work_eq r ops e ht)]

end GI.Position.Batches.Mixed.CoverRule
