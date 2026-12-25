module

public import GIReduce.Vector.Recursion.Program

@[expose] public section

/-!
# Extract the recursive occurrences from actual transcripts

A child carries its projected group, the retained marked positions and
the canonical coefficient basis. Repetitions in the trace are retained.
Span transport and intersection requests never produce children.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Vector

open GI.Tables GI.Selection GI.Primitive BudgetTest Module GI.FiniteAlgebra.Transport

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

namespace State

variable {W : Plan ι t} (z : State.{u} G P F W)

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]

def follow : z.Input → Option (State.{u} G P F W)
  | ⟨.inl ⟨i,_,.inr (.inl q)⟩,h⟩ => some (z.descend i q h (z.N.canonical z.p i q))
  | _ => none

theorem follow_present (q : z.Input) :
    (z.follow q).isSome = (recursive z.p z.N.D z.N.x q.val).isSome := by
  rcases q with ⟨⟨i,j,q|q|q|q⟩|q,h⟩ <;> rfl

variable {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
variable (f : z.Responses)

def children := (z.trace e f).filterMap z.follow

theorem children_length : (z.children e f).length ≤ z.branches := by
  have h := z.trace_branch e f
  rw [List.length_filterMap_eq_countP] at h
  rw [children,List.length_filterMap_eq_countP]
  apply le_trans _ h
  apply le_of_eq
  apply List.countP_congr
  intro q _
  rw [z.follow_present]
  rfl

private theorem impossible {X : Type*} {x : X} (h : none = some x) : False := by cases h

theorem child_mem (x : State.{u} G P F W) (hx : x ∈ z.children e f) :
    ∃ (i : z.p.Index) (q : z.N.Vector z.p i) (h : z.N.Valid z.p i q),
      x = z.descend i q h (z.N.canonical z.p i q) := by
  obtain ⟨⟨⟨i,j,q|q|q|q⟩|q,h⟩,_,he⟩ := List.mem_filterMap.mp hx
  · exact False.elim (impossible (x := x) he)
  · exact ⟨i,q,h,(Option.some.inj he).symm⟩
  all_goals exact False.elim (impossible (x := x) he)

theorem child_degree (x : State.{u} G P F W) (hx : x ∈ z.children e f) :
    x.N.degree < z.N.degree := by
  obtain ⟨i,q,h,rfl⟩ := z.child_mem e f x hx
  exact z.smaller i q h _

theorem child_bank (x : State.{u} G P F W) (hx : x ∈ z.children e f) :
    (z.children e f).length * x.bank ≤ z.bank := by
  obtain ⟨i,q,h,rfl⟩ := z.child_mem e f x hx
  exact (Nat.mul_le_mul_right _ (z.children_length e f)).trans (z.bank_step i q h _)

variable (replies : ∀ x : State.{u} G P F W, x.Responses)

def tree : Selection.Tree (State.{u} G P F W) where
  rank x := x.N.degree
  next x := x.children e (replies x)
  smaller x := x.child_degree e (replies x)

end State
end GI.Position.Batches.Mixed.Vector
