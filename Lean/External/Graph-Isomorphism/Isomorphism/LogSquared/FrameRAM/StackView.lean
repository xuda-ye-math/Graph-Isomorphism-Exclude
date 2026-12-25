module

public import Isomorphism.LogSquared.FrameRAM.StackCall

@[expose] public section

/-! # The complete numerical and entry inputs for a stacked recursive call -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.LogSquared.Wide.Wire.CoordinatePlay
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace Stacks

namespace Call
abbrev encode (a : Call) (x : a.V) := put a.b x

def Frames (Γ : Formula.Context α) (a : α → Call) :=
  ∀ {β : Type} {Δ : Formula.Context β} {u : β → α}, Inclusion Γ Δ u →
    ∀ (j : ∀ i, Fin (a (u i)).r) (l : ∀ i, Fin (a (u i)).n),
      Num Δ (fun i => (j i).val) → Num Δ (fun i => (l i).val) →
      Word Δ (fun i => vector (a (u i)).b (((a (u i)).q.first (j i)).val (l i))) ∧
      Word Δ (fun i => vector (a (u i)).b (((a (u i)).q.last (j i)).val (l i)))

def Movements (Γ : Formula.Context α) (a : α → Call) :=
  ∀ {β : Type} {Δ : Formula.Context β} {u : β → α}, Inclusion Γ Δ u →
    ∀ (g : ∀ i, (a (u i)).G) (j l : ∀ i, Fin (a (u i)).n),
      Scan.Table Δ (fun i => (a (u i)).act (g i)) →
      Num Δ (fun i => (j i).val) → Num Δ (fun i => (l i).val) →
      Word Δ (fun i => vector (a (u i)).b ((a (u i)).ρ.act (g i) (Pi.single (j i) 1) (l i)))

structure View (Γ : Formula.Context α) (a : α → Call) : Prop where
  field : Nonunit.Visible Γ (fun i => (a i).b)
  copies : Num Γ (fun i => (a i).n)
  rank : Num Γ (fun i => (a i).r)
  degree : Num Γ (fun i => (a i).degree)
  seeds : PermList Γ (fun i => (a i).seeds.entries.map (a i).act)
  both : Frames Γ a
  motion : Movements Γ a

variable {a : α → Call} (h : View Γ a)
include h

theorem View.frames :
    Word Γ (fun i => (a i).encode (Stack.frame (a i).q.first)) ∧
    Word Γ (fun i => (a i).encode (Stack.frame (a i).q.last)) := by
  constructor
  · apply pack h.field h.copies h.rank
    intro β Δ u inc j l hj hl
    exact (h.both inc j l hj hl).1.congr fun i =>
      congrArg (vector (a (u i)).b) (frame _ _ _).symm
  · apply pack h.field h.copies h.rank
    intro β Δ u inc j l hj hl
    exact (h.both inc j l hj hl).2.congr fun i =>
      congrArg (vector (a (u i)).b) (frame _ _ _).symm

end Call
end Stacks

end GI.LogSquared.FrameRAM
end
