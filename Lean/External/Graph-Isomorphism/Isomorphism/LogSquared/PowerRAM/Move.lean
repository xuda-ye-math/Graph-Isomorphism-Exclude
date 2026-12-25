module

public import Isomorphism.LogSquared.PowerRAM.Advance

@[expose] public section

/-! # A nonterminal level consumes exactly its first parent map -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.PowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.FactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
structure Move (x : Fiber) (V : ℕ) where
  n : ℕ
  m : ℕ
  ρ : RightAction x.H (Fin n)
  σ : RightAction x.H (Fin m)
  p : Layer ρ σ
  h : Star.Limits (Wide.width x.X.d x.X.w) V p
  decrease : m < n
  up : Star.Tower (Wide.width x.X.d x.X.w) V σ
  M : Cells x.H n

variable {x : Fiber} {V : ℕ}

namespace Move
variable (z : Move x V)
abbrev stage := State.layer (x := x) z.p z.h z.M
abbrev start : State x V := ⟨z.n,z.ρ,.step z.p z.h z.decrease z.up,z.M⟩
abbrev finish : State x V := ⟨z.m,z.σ,z.up,z.stage.rows⟩

theorem larger : 2 ≤ z.n :=
  Nat.succ_le_of_lt (lt_of_le_of_lt z.finish.positive z.decrease)

theorem compact : SmallCells x.s z.stage.rows := by
  intro i j
  rw [Stage.cell]
  unfold Stage.program Sweep.Port.output
  erw [Gate.run]
  exact Star.pair_size x.D.base z.stage.port [] (Factors.empty x.D) z.p z.h i
    (Factors.kernel x.D z.ρ) z.M j _

end Move

namespace State
variable (u : State x V)

theorem move (h : 2 ≤ u.n) : ∃ z : Move x V, u = z.start := by
  obtain ⟨n,ρ,T,M⟩ := u
  cases T with
  | root => exact (Nat.not_succ_le_self 1 h).elim
  | step p l hd up => exact ⟨⟨_,_,_,_,p,l,hd,up,M⟩,rfl⟩

theorem drops (h : 2 ≤ u.n) : u.next.n < u.n := by
  obtain ⟨z,rfl⟩ := u.move h
  exact z.decrease

abbrev first := u.M ⟨0,u.positive⟩ ⟨0,u.positive⟩

theorem terminal (h : ¬2 ≤ u.n) :
    u.next = u ∧ x.X.log u.solve = [] ∧ x.X.output u.solve = u.first := by
  obtain ⟨n,ρ,T,M⟩ := u
  cases T with
  | root => exact ⟨rfl,rfl,rfl⟩
  | step p l hd up =>
    exact (h (Move.larger (x := x) ⟨_,_,_,_,p,l,hd,up,M⟩)).elim

end State

end GI.LogSquared.Wide.Wire.PowerPlay
end
