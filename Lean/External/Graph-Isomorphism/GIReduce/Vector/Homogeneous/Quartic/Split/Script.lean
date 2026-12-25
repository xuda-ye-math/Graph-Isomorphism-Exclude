module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Order
public import GIReduce.Vector.Homogeneous.Quartic.Split.Attachment
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Action

@[expose] public section

/-!
# The ordered split transcript

One typed question for each ordered pair is followed by a single
preliminary question containing the computed table. The counts hold
for arbitrary replies and the correctness proof uses only this trace.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic.Script

open GI.Tasks GI.Bound GI.Vector.Homogeneous GI.FiniteAlgebra.Transport

variable {p d u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (I : Type)

abbrev Ask := (I × I) ⊕ (I → I → N.Clipped)

abbrev Output : Ask N I → Type
  | .inl _ => N.Clipped
  | .inr _ => N.Raw

variable {N I}

def tag : Ask N I → Kind
  | .inl _ => .vector
  | .inr _ => .preliminary

def Good (A : Relative N u w v) (S : Split.System A.linear A.top.ker I)
    (y : N.VectorPair) : ∀ z, Output N I z → Prop
  | .inl (i,j), a => answers a.data = A.denote ⁻¹' S.table y.source y.target i j
  | .inr cells, a => A.ExactCells S y cells → y.Good a

variable [DecidableEq I]

def collect (N : GI.Vector.Affine.Frame.{0,0} p P d) :
    List (I × I) → Query (Output N I) (I → I → N.Clipped)
  | [] => .done (fun _ _ => N.reject)
  | z :: l => .ask (.inl z) fun a => (collect N l).bind fun h =>
    .done fun i j => if (i,j) = z then a else h i j

variable (f : ∀ z, Output N I z) (l : List (I × I))

theorem collect_run (i j : I) (h : (i,j) ∈ l) :
    (collect N l).run f i j = f (.inl (i,j)) := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    rw [collect,Query.run,Query.run_bind,Query.run]
    by_cases he : (i,j) = z
    · subst z
      exact ite_eq_left rfl
    refine (ite_eq_right he).trans ?_
    exact ih ((List.mem_cons.mp h).resolve_left he)

theorem collect_trace : (collect N l).requests f = l.map Sum.inl := by
  induction l <;> simp_all [collect,Query.requests]

theorem collect_cost : (collect N l).localCost f = 0 := by
  induction l <;> simp_all [collect,Query.localCost]

variable [Fintype I] (fee : ℕ) (A : Relative N u w v)
    (S : Split.System A.linear A.top.ker I) (base : I)

def program : Query (Output N I) N.Raw :=
  .charge fee ((collect N (pairs A S base)).bind fun h => .ask (.inr h) .done)

theorem trace : (program fee A S base).requests f =
    (pairs A S base).map Sum.inl ++ [.inr ((collect N (pairs A S base)).run f)] := by
  simp only [program,Query.requests,Query.requests_bind,collect_trace]

theorem cost : (program fee A S base).localCost f = fee := by
  simp only [program,Query.localCost,Query.localCost_bind,collect_cost,add_zero]

theorem valid (y : N.VectorPair)
    (h : ∀ z ∈ (program fee A S base).requests f, Good A S y z (f z)) :
    y.Good ((program fee A S base).run f) := by
  rw [trace] at h
  rw [program,Query.run,Query.run_bind]
  change y.Good (f (.inr ((collect N (pairs A S base)).run f)))
  apply h (.inr ((collect N (pairs A S base)).run f)) (List.mem_append_right _ List.mem_cons_self)
  intro i j
  have hm := pairs_full A S base i j
  rw [collect_run f _ _ _ hm]
  exact h (.inl (i,j)) (List.mem_append_left _ (List.mem_map_of_mem hm))

omit [DecidableEq I] [Fintype I] in
theorem ledger (a : I → I → N.Clipped) :
    (Branch.Series.attachments tag (l.map Sum.inl ++ [.inr a])).length = 1 ∧
      (Branch.Series.vectors tag (l.map Sum.inl ++ [.inr a])).length = l.length := by
  induction l <;> simp_all [Branch.Series.attachments,Branch.Series.vectors,tag]

theorem counts :
    (Branch.Series.attachments tag ((program fee A S base).requests f)).length = 1 ∧
      (Branch.Series.vectors tag ((program fee A S base).requests f)).length = Fintype.card I ^ 2 := by
  rw [trace]
  have hc := pairs_length A S base
  rw [← hc]
  exact ledger _ _

end GI.Faithful.Ordinary.Frame.Quartic.Script
