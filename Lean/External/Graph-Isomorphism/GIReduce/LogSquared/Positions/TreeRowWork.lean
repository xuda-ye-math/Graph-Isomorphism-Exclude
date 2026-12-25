module

public import GIReduce.LogSquared.Positions.TreeActualSchedule
public import GIReduce.Query.Substitute

@[expose] public section

/-!
# Keep each ordered pair's adaptive request types and measured dimensions
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open FrameTree.Levels

structure Work (α : Type) where
  Job : Type
  Reply : Job → Type
  dim : Job → ℕ
  plan : Query Reply α

namespace Work
variable {α β : Type} (u : Work α)

def dims (f : ∀ j, u.Reply j) := (u.plan.requests f).map u.dim

def Priced (m c : ℕ) := ∀ f, squares (u.dims f) ≤ c ∧ ∀ d ∈ u.dims f, d ≤ m

def map (g : α → β) : Work β :=
  ⟨u.Job,u.Reply,u.dim,u.plan.bind (fun a => .done (g a))⟩

theorem map_dims (g : α → β) (f : ∀ j, u.Reply j) :
    (u.map g).dims f = u.dims f := by
  simp only [dims,map,Query.requests_bind,Query.requests,List.append_nil]

theorem map_priced (g : α → β) {m c : ℕ} (h : u.Priced m c) :
    (u.map g).Priced m c := by
  intro f
  rw [u.map_dims g f]
  exact h f

variable {I : Type} {A : I → Type} (z : ∀ i, Work (A i))

abbrev JobAt := (i : I) × (z i).Job

abbrev ReplyAt (a : JobAt z) := (z a.1).Reply a.2

def sizeAt (a : JobAt z) := (z a.1).dim a.2

def tag (i : I) (j : (z i).Job) : Query (ReplyAt z) ((z i).Reply j) :=
  .ask ⟨i,j⟩ Query.done

def resolve (i : I) := (z i).plan.substitute (tag z i)

def join (p : Query A α) : Work α :=
  ⟨JobAt z,ReplyAt z,sizeAt z,p.substitute (resolve z)⟩

end Work
end Batch

end Mixed
end GI.LogSquared.Positions
end

