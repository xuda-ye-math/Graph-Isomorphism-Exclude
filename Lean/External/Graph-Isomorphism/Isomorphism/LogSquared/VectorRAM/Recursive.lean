module

public import Isomorphism.LogSquared.VectorRAM.Indexed
public import Isomorphism.LogSquared.VectorRAM.Paid
public import Isomorphism.LogSquared.TerminalRAM.Equation

@[expose] public section

/-! # A transcript for the affine tree rooted at a large cyclic exit -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Motion
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Bound GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.LogSquared.Feedback
open GI.Quartic.Large.Linear
open GI.LogSquared.Wide.Focused Track VectorEntry.Carrier
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
variable {e : ℕ}
set_option maxRecDepth 3200
set_option maxHeartbeats 850000


open VectorEntry
open Jobs.VectorRAM
open GI.LogSquared.CoreRAM (Packet)

open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open Jobs.VectorRAM.WideTraversal

structure Solver (x : WideEnd.Scene e) where
  work : ℕ
  calls : ℕ
  simple : TerminalEntry.SimpleAt x.a.x.F x.a.c x.a.w x.a.u x.size work calls
    x.N x.y.problem.denote

namespace Solver
variable {x : WideEnd.Scene e} (s : Solver x)

def root : WideTraversal.Root where
  e := e
  h := x.a
  job := x.y
  hdn := TerminalEntry.degree x.a.x.j e
  n := x.size
  bounded := x.y.bounded
  sourced := x.y.sourced
  ordered := x.leaf.ordered
  work := s.work
  calls := s.calls
  denominator := ⟨x.S.relations,x.S.relations_exact,x.S.relations_length⟩
  simple := s.simple

abbrev action := s.root.solve x.pair
abbrev log := x.a.port.log s.action.body
abbrev response := Jobs.vectorReply x.N (s.action.body.run x.a.f)

end Solver

abbrev Satisfies (e : ℕ) := ∀ x : WideEnd.Scene e, Solver x → Prop

def decline (C : Satisfies e) : Test e := fun h v s l y =>
  ∃ (ord : v.frame.points.Nodup) (hs : v.problem.findCore = .inl s)
    (Q : Solver (⟨h,⟨v,ord,s,hs⟩⟩ : WideEnd.Scene e)), C _ Q ∧ l = Q.log ∧ y = Q.response

def Screens (C : Satisfies e) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (x : α → WideEnd.Scene e),
    Host.Shown Γ (fun i => (x i).a) → WideEnd.Input Γ x →
    Num Γ (fun i => (x i).size) → (∀ i, (x i).reps = []) →
    ∀ (s : ∀ i, Solver (x i)), (∀ i, C (x i) (s i)) →
    WideTraversal.Screens Γ (fun i => (s i).root)

theorem down {C : Satisfies e} (ready : Screens C) : Down (decline C) := by
  intro α Γ x h g size high l y ok
  have witness (i : α) : ∃ s : Solver (x i), C _ s ∧ l i = s.log ∧ y i = s.response := by
    obtain ⟨_,_,s,hs⟩ := ok i
    exact ⟨s,hs⟩
  choose s hs hl hy using witness
  have f : WideTraversal.Screens Γ (fun i => (s i).root) := ready x h g size high s hs
  exact (WideTraversal.solve (a := fun i => (s i).root) f h.degree size (y := fun i => (x i).pair)
    g.equation.write).congr (fun i => (hl i).symm) (fun i => (hy i).symm)

end GI.LogSquared.Wide.Wire.Payload.Motion
end
