module

public import Isomorphism.LogSquared.FrameRAM.PassChoice
public import Isomorphism.LogSquared.FrameRAM.PassSpace
public import Isomorphism.LogSquared.FrameRAM.AffineFinish

@[expose] public section

/-! # Short certificates for the consecutive approximations of a cyclic transporter -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open Blocks Blocks.Sections
namespace RadicalPass
structure Job where
  K : Type
  [field : Field K]
  A : Type
  [ring : Ring A]
  [algebra : Algebra K A]
  [finiteA : Module.Finite K A]
  V : Type
  [additive : AddCommGroup V]
  [base : Module K V]
  [moduleA : Module A V]
  [tower : IsScalarTower K A V]
  [finiteV : Module.Finite K V]
  G : Type
  [group : Group G]
  [finiteG : Finite G]
  U : Blocks.Sections.Cover A K G V
  x : V
  y : V
  n : ℕ
  act : G →* Perm n
  faithful : Function.Injective act
  seeds : Seeds G

attribute [instance] Job.field Job.ring Job.algebra Job.finiteA Job.additive Job.base Job.moduleA
  Job.tower Job.finiteV Job.group Job.finiteG
namespace Job
variable (a : Job)

abbrev limit := finrank a.K a.A
abbrev Ticket := a.U.Ticket a.x a.y
abbrev State (j : ℕ) := Stack.Reply (a.U.solutionsAt a.x a.y j)
abbrev put (j : ℕ) (r : a.State j) := Solvable.reply a.act r.answer
abbrev labels := {g | a.U.move (Submodule.span a.A {a.x}) g = Submodule.span a.A {a.y}}

def initial : a.State 0 :=
  ⟨Tables.Subset.whole a.seeds.entries,
    (Tables.Subset.whole_correct a.seeds.top).trans (a.U.approx_zero _ _).symm, by
      rintro c h
      cases h
      exact a.seeds.short⟩

def miss (j : ℕ) (r : a.State j) (he : r.answer = none) : a.State (j+1) :=
  ⟨none,a.U.no_next _ _ r he,fun _ h => by contradiction⟩

def done (r : a.State a.limit) : Stack.Reply a.labels :=
  ⟨r.answer,r.sound.trans (a.U.approx_end _ _),r.short⟩

abbrev onTicket (t : a.Ticket) := a.act.comp (Tail.group t.coset).subtype

theorem lift (t : a.Ticket) (r : Stack.Reply t.input.labels) :
    (t.lift r).answer =
      GI.FiniteAlgebra.Dispatch.Result.shift (Tail.group t.coset).subtype t.coset.rep r.answer := rfl

end Job
end RadicalPass

end GI.LogSquared.FrameRAM
end
