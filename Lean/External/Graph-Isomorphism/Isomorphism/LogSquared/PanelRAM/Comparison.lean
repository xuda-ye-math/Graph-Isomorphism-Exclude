module

public import Isomorphism.LogSquared.PanelRAM.Rule
public import Isomorphism.LogSquared.BoardRAM.Recover
public import Isomorphism.LogSquared.BoardRAM.Setting
public import Isomorphism.LogSquared.BoardRAM.Success

@[expose] public section

/-! # Identify the actual short comparison in the first chart stage -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Panel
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
open Jobs.ChartRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

open ShortBoards
variable {h : Host e} {main : GI.CFSG}
namespace Visit
variable (z : Visit h main) (hs : z.y.C.selected = true)

abbrev view := current z.y.setting hs
abbrev same := (z.view hs).sameTop z.y.U z.y.M
abbrev draw (ok : z.same hs = true) := ShortBoards.pair (z.view hs) z.y.U z.y.M ok
abbrev offset := ShortBoards.shift (z.view hs)
abbrev decode (ok : z.same hs = true)
    (a : GI.Tables.Answer (pairGroup (z.view hs) z.y.U z.y.M ok)) :=
  z.y.C.packed (ShortBoards.recover (z.view hs) z.y.U z.y.M ok a)

theorem failed (hn : z.same hs ≠ true) :
    (z.chosen hs).body = .charge h.fee (.done none) := by
  unfold chosen Selected.first Selected.route
  dsimp only
  split
  · rename_i ok
    exact (hn ok).elim
  rfl

theorem paired (ok : z.same hs = true) :
    ∃ r : Trial h.port (z.draw hs ok),
      (z.chosen hs).body = r.branch 1 (z.offset hs) (z.decode hs ok) := by
  unfold chosen Selected.first Selected.route
  dsimp only
  split
  · exact Trial.dispatched (x := h.port) (t := z.draw hs ok) 1 (z.offset hs) z.y.go
      _ _ _ _ _ h.fee _ (z.decode hs ok) _ _
  rename_i hn
  exact (hn ok).elim

end Visit

end GI.LogSquared.Wide.Wire.Payload.Panel
end
