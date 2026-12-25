module

public import GIReduce.LogSquared.Positions.TreeRowTrace
public import GIReduce.LogSquared.Positions.TreeIssued

@[expose] public section

/-!
# Partition the exact recursive jobs by ordered calls before passing to numerical weights
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open FrameTree.Levels

namespace Work
variable {α β Y : Type} (w : Work α)
    (allowed : List Y) (m : ℕ) (price : Y → ℕ)

def Traced := ∀ service, ∃ l : List (Y × List w.Job),
  (l.map Prod.fst).Sublist allowed ∧ l.flatMap Prod.snd = w.plan.requests service ∧
  ∀ z ∈ l, squares (z.2.map w.dim) ≤ price z.1 ∧ ∀ j ∈ z.2, w.dim j ≤ m

theorem traced_map (g : α → β) (h : w.Traced allowed m price) :
    (w.map g).Traced allowed m price := by
  intro f
  obtain ⟨l,hl,he,hc⟩ := h f
  refine ⟨l,hl,?_,hc⟩
  change l.flatMap Prod.snd = (w.plan.bind fun a => Query.done (Reply := w.Reply) (g a)).requests _
  erw [Query.requests_bind,Query.requests,List.append_nil]
  exact he

def direct (a : α) : Work α :=
  ⟨Empty,fun _ => Unit,fun _ => 0,.done a⟩

theorem direct_trace (a : α) : (direct a).Traced allowed m price :=
  fun _ => ⟨[],List.nil_sublist _,rfl,by simp⟩

variable {I : Type} {A : I → Type} (z : ∀ i, Work (A i))
    (f : ∀ a, ReplyAt z a)

def actual (i : I) := (resolve z i).requests f

theorem actual_cost (i : I) {c : ℕ} (h : (z i).Priced m c) :
    squares ((actual z f i).map (sizeAt z)) ≤ c ∧
      ∀ j ∈ actual z f i, sizeAt z j ≤ m := by
  have he := child_dims z f i
  obtain ⟨ha,hb⟩ := h (Query.induced (tag z i) f)
  rw [← he] at ha hb
  exact ⟨ha,fun j hj => hb _ (List.mem_map_of_mem hj)⟩

end Work
end Batch

end Mixed
end GI.LogSquared.Positions
end

