module

public import Isomorphism.LogSquared.SyncRAM.Schedule
public import Isomorphism.LogSquared.BoardRAM.JointRecover
public import Isomorphism.LogSquared.BoardRAM.Success
public import Isomorphism.LogSquared.BoardRAM.Setting

@[expose] public section

/-! # Identify the synchronized comparison with the one-row diagonal test -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Joint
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

open GI.Abelian.Preliminary GI.Abelian.Preliminary.Cover GI.Service GI.Height
open GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.ShortRead.Pullback
open VectorEntry
open Jobs.ChartRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

open ShortBoards
variable {h : Host e} {main : GI.CFSG}
namespace Choice
variable (u : Choice h main)

abbrev view := current u.x u.hs
abbrev same := u.view.jointCommon u.y.U
abbrev draw (ok : u.same = true) := ShortBoards.joint u.view u.y.U ok
abbrev offset := ShortBoards.shift u.view
abbrev decode (ok : u.same = true) (a : GI.Tables.Answer (jointGroup u.view u.y.U ok)) :=
  u.y.C.packed (ShortBoards.jointRecover u.view u.y.U ok a)

theorem failed (hn : u.same ≠ true) :
    u.start.body = .charge h.fee (.done none) := by
  unfold start Scene.first Synchronized.first Synchronized.route
  dsimp only
  split
  · rename_i ok
    exact (hn ok).elim
  rfl

theorem paired (ok : u.same = true) :
    ∃ r : ShortBoards.Trial h.port (u.draw ok),
      u.start.body = r.branch 1 u.offset (u.decode ok) := by
  unfold start Scene.first Synchronized.first Synchronized.route
  dsimp only
  split
  · exact ShortBoards.Trial.dispatched (x := h.port) (t := u.draw ok) 1 u.offset u.y.go
      _ _ _ _ _ h.fee _ (u.decode ok) _ _
  rename_i hn
  exact (hn ok).elim

end Choice

end GI.LogSquared.Wide.Wire.Payload.Joint
end
