module

public import GIReduce.Position.Batches.Selection
public import GIReduce.Position.Batches.Restore
public import GIReduce.Algebra.Finite.ProjectiveRows
public import GIReduce.Algebra.Finite.LinearService
public import GIReduce.Query

@[expose] public section

/-!
# A genuine linear request for each right tail

All requests use the same solvable subgroup on the same permutation
domain. The source and target carry rank-one rows in End(V), of ambient
dimension n². The target moves back by the full tail, including the
representative of the relaxed coset.
-/

noncomputable section

namespace GI.Position.Batches.Selection

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

variable {S G F V P : Type*} [Group S] [Group G] [Field F] [AddCommGroup V] [Module F V]
    [Fintype P] {K : Subgroup S} {cap size : ℕ} (C : Selection K cap size)
    (σ : RightAction S P) (ps : List P) (hσ : Function.Injective σ.toPerm) (hp : ∀ p, p ∈ ps)
    (ρ : ProjectiveRight F G V) {n : ℕ} (b : Basis (Fin n) F V)
    (rs ts : List V) (p : S →* G) (z : G)

def question (r : S) : LinearQuestion F C.T (End F V) P where
  solvable := C.solvable
  generators := internal C.generators
  generated := C.generators_internal
  faithful := σ.comap C.T.subtype
  injective := restricted_faithful σ C.T hσ
  points := ps
  complete := hp
  dimension := n*n
  basis := b.end.reindex finProdFinEquiv
  action := (ρ.comap (p.comp C.T.subtype)).conjugation
  source := ProjectiveRight.endRows b rs
  target := ρ.shiftedRows b ts (p r*z)

theorem question_size (r : S) :
    let q := C.question σ ps hσ hp ρ b rs ts p z r
    q.generators.length ≤ size ∧ q.dimension = n*n ∧ q.source.length = rs.length*n ∧
      q.target.length = ts.length*n := by
  exact ⟨by simpa [question, internal] using C.small,rfl,ProjectiveRight.endRows_length b rs,
    ProjectiveRight.shiftedRows_length _ _ _ _⟩

theorem question_exact (r : S) :
    (C.question σ ps hσ hp ρ b rs ts p z r).solutions =
      {h : C.T | (ρ.subspaces.comap p).act (rowSpan F rs) (h.val*r) =
        ρ.subspaces.act (rowSpan F ts) z⁻¹} := by
  ext h
  refine (ρ.shiftedRows_iff b rs ts (p.comp C.T.subtype) (p r*z) h).trans ?_
  change ρ.subspaces.act (rowSpan F rs) (p h.val*(p r*z)) = rowSpan F ts ↔
    ρ.subspaces.act (rowSpan F rs) (p (h.val*r)) = ρ.subspaces.act (rowSpan F ts) z⁻¹
  rw [map_mul, ← mul_assoc, RightAction.act_mul _ _ _ z, RightAction.act_eq_iff _ _ _ z, eq_comm]

variable (ks : List S)

def trials : List S → Query
    (LinearQuestion.Reply (F := F) (H := C.T) (V := End F V) (P := P))
    (List (Option (GeneratorCoset S)))
  | [] => .done []
  | r :: l =>
    .ask (C.question σ ps hσ hp ρ b rs ts p z r) fun a =>
      (trials l).bind fun t => .done (bringBack ks C.T.subtype r a.answer :: t)

variable (service : ∀ q : LinearQuestion F C.T (End F V) P, q.Reply)

theorem trials_run (l : List S) :
    (C.trials σ ps hσ hp ρ b rs ts p z ks l).run service =
      l.map fun r => bringBack ks C.T.subtype r
        (service (C.question σ ps hσ hp ρ b rs ts p z r)).answer := by
  induction l with
  | nil => rfl
  | cons r l ih => rw [trials, Query.run, Query.run_bind, ih, Query.run, List.map_cons]

theorem trials_requests (l : List S) :
    (C.trials σ ps hσ hp ρ b rs ts p z ks l).requests service =
      l.map (C.question σ ps hσ hp ρ b rs ts p z) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [trials, Query.requests, Query.requests_bind, Query.requests, List.append_nil,
      ih, List.map_cons]

end GI.Position.Batches.Selection
