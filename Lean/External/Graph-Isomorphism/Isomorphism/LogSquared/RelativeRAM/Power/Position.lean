module

public import Isomorphism.LogSquared.RelativeRAM.Power.Cursor

@[expose] public section

/-! # Expose the indexed static instruction and the terminal singleton -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic
variable {x : Fiber} {V : ℕ}
namespace Trail
variable (u : Trail x V)

theorem present (h : 0 < u.h) : u.head.isSome := by
  obtain ⟨X,E,W,_,_,_,_,p,c⟩ := u
  cases p with
  | root => exact (Nat.lt_irrefl 0 h).elim
  | step => rfl

theorem active (j : Fin u.h) : 0 < (u.atStep j.val).h := by
  rw [remaining]
  exact Nat.sub_pos_of_lt j.isLt

abbrev instruction (j : Fin u.h) := (u.atStep j.val).head.get
  ((u.atStep j.val).present (u.active j))

theorem expose (a : Hop x) (e : u.head = some a) :
    ∃ z : Cells x.H a.l, u.word = Focus.grid x.D.base z ∧
      u.emit = x.X.log (a.send z) ∧ u.next.word = Focus.grid x.D.base (a.result z) := by
  obtain ⟨X,E,W,_,_,_,_,p,c⟩ := u
  cases p with
  | root => cases e
  | step q p r cov hf S limit up =>
    let t : Hop x := ⟨_,_,_,_,_,_,_,_,q,p,r,E,W,S,hf⟩
    have ha : t = a := Option.some.inj e
    subst a
    exact ⟨c,rfl,rfl,rfl⟩

theorem terminal (h : u.h = 0) : x.X.log u.solve = [] ∧
    ∃ z : Cells x.H 1, u.word = Focus.grid x.D.base z ∧
      x.X.output u.solve = shrink x.D.base (z 0 0) := by
  obtain ⟨X,E,W,_,_,_,_,p,c⟩ := u
  cases p with
  | root => exact ⟨rfl,c,rfl,rfl⟩
  | step => cases h

theorem stopped : u.last.h = 0 := (u.remaining u.h).trans (Nat.sub_self _)

theorem full : (List.finRange u.h).flatMap u.script = x.X.log u.solve := by
  have step (j : ℕ) :
      x.X.log (u.atStep j).solve = (u.atStep j).emit ++ x.X.log (u.atStep (j+1)).solve := by
    rw [atStep,atStep,Function.iterate_succ_apply']
    exact (u.atStep j).trace
  have e := emit_prefix Nat.succ (fun j => (u.atStep j).emit)
    (fun j => x.X.log (u.atStep j).solve) step u.h 0
  simp only [Nat.succ_iterate,zero_add] at e
  change _ = _ ++ x.X.log u.last.solve at e
  rw [(u.last.terminal u.stopped).1] at e
  exact (e.trans (List.append_nil _)).symm

end Trail

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
