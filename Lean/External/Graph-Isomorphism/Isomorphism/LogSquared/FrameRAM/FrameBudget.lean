module

public import Isomorphism.LogSquared.FrameRAM.SupportRead
public import GIMachine.First.Quartic.Terminal.Digits

@[expose] public section

/-! # A common allowance for variable support lengths, label counts and frame scans -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}
open GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.LogSquared.Positions Support
variable {l : ∀ i, List (a i).v.P.I} {k : α → ℕ}

def scanBits (z : Limits) :=
  2*(z.M + 4*z.t*z.a) + FrameTree.pairBits z.r z.t Test.familyCap

/-- A fixed threshold needs no extra input. In the growing case the caller
exposes one unary allowance for every subset and every batch. -/
def Scale (Γ : Formula.Context α) (a : α → Node) : Prop :=
  (∃ t : ℕ, ∀ i, (a i).z.t = t) ∨
    (Num Γ (fun i => (a i).z.t) ∧ ∃ n : α → ℕ, Num Γ n ∧ ∀ i, 2^scanBits (a i).z ≤ n i)

theorem Scale.transport (h : Scale Γ a) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) {v : β → Node} (eq : ∀ i, (v i).z = (a (e i)).z) :
    Scale Δ v := by
  rcases h with ⟨t,ht⟩ | ⟨u,n,b,w⟩
  · exact Or.inl ⟨t,fun i => (congrArg Limits.t (eq i)).trans (ht _)⟩
  exact Or.inr ⟨(u.weaken inc).congr (fun i => congrArg Limits.t (eq i).symm),
    n ∘ e,b.weaken inc,fun i => by rw [eq]; exact w _⟩

structure SpanRead (Γ : Formula.Context α) (a : α → Node)
    (l : ∀ i, List (a i).v.P.I) (k : α → ℕ) : Prop where
  width : Num Γ k
  rows : Num Γ (fun i => (words (l i).length (k i)).length)
  room : ∃ n : α → ℕ, Num Γ n ∧ ∀ i, 2^(2*((a i).z.M + k i*(a i).z.a)) ≤ n i

theorem SpanRead.transport (h : SpanRead Γ a l k) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) {v : β → Node} {s : ∀ i, List (v i).v.P.I}
    (eq : ∀ i, (v i).z = (a (e i)).z) (len : ∀ i, (s i).length = (l (e i)).length) :
    SpanRead Δ v s (k ∘ e) := by
  obtain ⟨n,b,w⟩ := h.room
  refine ⟨h.width.weaken inc,(h.rows.weaken inc).congr ?_,n ∘ e,b.weaken inc,?_⟩
  · intro i
    rw [len]
    rfl
  intro i
  rw [eq]
  exact w _

theorem SpanRead.pull (h : SpanRead Γ a l k) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) :
    SpanRead Δ (a ∘ e) (fun i => l (e i)) (k ∘ e) :=
  h.transport inc (fun _ => rfl) (fun _ => rfl)

end Node

end GI.LogSquared.FrameRAM
end
