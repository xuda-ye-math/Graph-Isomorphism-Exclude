module

public import GIReduce.Position.Batches.Mixed.Operations
public import GIReduce.Position.Batches.Selection.Run

@[expose] public section

/-!
# Restoration using a computed solvable subgroup

From the relaxed generator coset, the abelian factor descent computes a
solvable subgroup. Combining it with the support kernel covers the
generator group at the proved index. Only genuine linear transport
is passed to an external service.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Node

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module BudgetTest WreathAction

universe u
variable {G P : Type} {ι F : Type*} {t : ℕ} [Group G] [DecidableEq ι] [Field F]
  (N : Node.{u} G ι P F t) (C : N.Cover)

abbrev family := N.A.batchFamily N.η C.p N.D N.hc t C.covers

variable [Fintype P] [DecidableEq P] [DecidableEq G] [Finite G] (ops : Operations.{u} P F)
  (ht : 0 < t) (hd : N.degree ≤ 2^t) (z : GeneratorCoset N.L)

local instance : DecidableEq N.L := N.R.actualEq

abbrev branchDomain :
    Domain (Family.positionMap N.A.action N.η (listGroup z.generators).subtype) P :=
  (N.R.domain.restrict N.η N.R.injective).restrict _
    (listGroup z.generators).subtype_injective

def select : Domain.Selected
    (Family.positionMap N.A.action N.η (listGroup z.generators).subtype) P t :=
  let d := N.branchDomain z
  let s := internal z.generators
  let hs : listGroup s = ⊤ := internal_generated _
  d.select (N.A.ambient.subtype_injective.comp
    (N.R.injective.comp (listGroup z.generators).subtype_injective))
    N.R.positions N.R.complete s hs ht hd (fun i =>
      (Family.local_bound N.η _ i).trans (N.R.local_order i))

def restorePlan : Query
    (LinearQuestion.Reply (F := F) (H := (N.select ht hd z).T) (V := End F N.V) (P := P))
    (Option (GeneratorCoset N.L)) :=
  Family.recover N.x N.y N.η _ z.rep (N.branchDomain z) (N.select ht hd z)
    N.R.positions (internal z.generators) N.b N.a N.D

theorem restorePlan_size :
    let plan := N.restorePlan ht hd z
    let d := Nat.card P
    (plan.requests ops.linear).length ≤ 2^(245*N.degree) ∧
      (∀ q ∈ plan.requests ops.linear, q.generators.length ≤ d*d ∧ q.dimension = N.n*N.n ∧
        q.source.length = N.m*N.n ∧ q.target.length = N.m*N.n) ∧
      (∀ c, plan.run ops.linear = some c → c.generators.length ≤ d*d) :=
  Family.recover_size N.x N.y N.η _ z.rep (N.branchDomain z) (N.select ht hd z)
    N.R.positions (internal z.generators) N.b N.a ops.linear N.R.complete (internal_generated _)

variable [Finite F] (E : (N.family C).Choices N.x)

theorem restorePlan_exact (hz : z.solutions = (N.family C).relaxed N.x N.y E N.η) :
    answers ((N.restorePlan ht hd z).run ops.linear) = N.solutions := by
  apply (N.family C).recover_correct_for N.x N.y E N.η _ z.rep (N.branchDomain z)
    (N.select ht hd z) N.R.positions (internal z.generators) N.b N.a ops.linear
    N.R.complete (internal_generated _) _ N.A.ambient.subtype_injective
    N.R.injective (listGroup z.generators).subtype_injective
  · rw [Subgroup.subtype_range]
    exact hz
  · intro h
    change Scheme.budget = Scheme.full at h
    contradiction

def finish (a : Option (GeneratorCoset N.L))
    (ha : answers a = (N.family C).relaxed N.x N.y E N.η) : N.Result :=
  match a with
  | none => ⟨none,((N.family C).empty N.x N.y E N.η ha.symm).symm,fun _ h => by contradiction⟩
  | some z =>
    let r := (N.restorePlan ht hd z).run ops.linear
    ⟨N.R.shorten r,(N.R.shorten_exact r).trans (N.restorePlan_exact C ops ht hd z E ha),
      N.R.shorten_short r⟩

end GI.Position.Batches.Mixed.Node
