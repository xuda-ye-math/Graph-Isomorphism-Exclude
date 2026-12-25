module

public import GIReduce.Query.Saved
public import GIReduce.Position.Budget.Child
public import GIReduce.Position.Budget.Jobs
public import GITheory.Position.Budget.Batch

@[expose] public section

/-!
# Dialogue for all recursive children of the aligned batch

Save answers by row and left coset representative. The service sees a
mixed transport problem on the cyclic subspace with its actual induced
action. It does not need to know the parent row or a putative solution.
-/

namespace GI.Position.Batches.Context.Corrections

open BudgetTest GI.FiniteAlgebra.Transport WreathAction

universe u v
variable {F V C : Type*} {H : Type u} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {M Y : Subgroup H} {U : Submodule F V}
  {G X : Type v} [Group G] [DecidableEq G] [DecidableEq X]
  (E : D.Corrections M U) (w : M →* Wreath G X) (t : ℕ) (xs : List X)
  (s : List (D.batchGroup M U)) (x y : U) (hu : U = D.orbitSpan Y x.val)
  (hc : D.Commutes Y M)

def issue (j : Job X (D.batchGroup M U)) : Child F Y U where
  B := E.testAlgebra (effective (D.batchMap U w) j.1)
  D := E.child hu hc (effective (D.batchMap U w) j.1)
  source := (E.lift j.2).val.unop x
  target := y

abbrev Record (X S Y : Type*) := Job X S × Option (GeneratorCoset Y)

abbrev Archive :=
  Query.Saved (Reply := Child.Reply (F := F) (H := Y) (V := U)) (fun _ z => z.answer)
    (E.issue w x y hu hc) (jobs (D.batchMap U w) xs t s)

def gather : Query (Child.Reply (F := F) (H := Y) (V := U)) (E.Archive w t xs s x y hu hc) :=
  Query.gather _ _ _

def prepare : Query (Child.Reply (F := F) (H := Y) (V := U))
    (List (Record X (D.batchGroup M U) Y)) :=
  (E.gather w t xs s x y hu hc).bind fun a => .done a.data

theorem issue_iff (j : Job X (D.batchGroup M U)) (v : Y) :
    v ∈ (E.issue w x y hu hc j).solutions ↔
      E.passes x y j.2 v.val (E.testAlgebra (kernel (D.batchMap U w) j.1)) :=
  by
    rw [← effective_eq]
    exact (E.passes_iff hu hc _ y j.2 v).symm

variable (service : ∀ q : Child F Y U, q.Reply)

theorem prepare_run :
    (E.prepare w t xs s x y hu hc).run service =
      (jobs (D.batchMap U w) xs t s).map fun j => (j,(service (E.issue w x y hu hc j)).answer) :=
  by rw [prepare,Query.run_bind,Query.run,gather,Query.gather_run]

theorem prepare_requests :
    (E.prepare w t xs s x y hu hc).requests service =
      (jobs (D.batchMap U w) xs t s).map (E.issue w x y hu hc) :=
  by rw [prepare,Query.requests_bind,gather,Query.gather_requests,Query.requests,List.append_nil]

theorem prepare_short (r : Record X (D.batchGroup M U) Y)
    (hr : r ∈ (E.prepare w t xs s x y hu hc).run service) : Short r.2 := by
  rw [prepare_run] at hr
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
  exact (service (E.issue w x y hu hc j)).short

end GI.Position.Batches.Context.Corrections
