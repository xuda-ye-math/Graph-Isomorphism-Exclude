module

public import Isomorphism.LogSquared.SyncRAM.Scene

@[expose] public section

/-! # The exact synchronized branch and its two child stages -/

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

variable {h : Host e}
namespace Scene
variable (y : Scene h)
variable (main : GI.CFSG) (b : Budget h)

abbrev first (rows : ∀ i, Nontrivial (y.K i)) (hs : y.C.selected = true) :=
  Synchronized.first y.C y.x.z y.q y.gate y.go y.valid y.moves y.onto y.uniform rows y.gamma
    y.U y.B y.gen y.adm main y.reach h.U h.T h.fee y.pos y.small y.normalized hs

abbrev start (rows : ∀ i, Nontrivial (y.K i)) (hs : y.C.selected = true) :=
  (y.first main rows hs).price b.room b.count

abbrev program :=
  Synchronized.casesOfChart y.valid y.B y.gen y.gamma y.x.z y.L y.action y.degree y.linked
    y.hw y.moves y.uniform main y.adm y.pos y.go h.U.reserve h.x.hd y.reach y.label b.a
    h.fee b.ordinary b.one y.full y.mass y.finish y.sound (y.start main b)

abbrev scriptType := GeneralCenters.Step y.H
abbrev result := GI.Tables.Answer y.H
abbrev observed (l : Script) :=
  Local.Capture h.W h.P h.f y.node (y.program main b).body
    ((y.program main b).visits h.f) l

variable (hn : ¬ y.x.blank) (hs : y.C.selected = true)
abbrev rows := y.valid.present hn y.uniform
abbrev data : y.valid.plain_cut.Geometry y.L :=
  ⟨y.action,y.degree,y.linked,y.rows hn⟩

abbrev plan :=
  Synchronized.plan y.valid y.B y.gen y.gamma y.x.z y.L (y.data hn) y.hw y.moves y.uniform
    main y.adm y.pos y.go h.U.reserve h.x.hd y.reach y.label hs b.a h.fee b.ordinary b.one
    (y.start main b (y.rows hn) hs)

abbrev pair : Jobs.AttachRAM.Pairing := ⟨y.x.setting hn,hs⟩

end Scene

end GI.LogSquared.Wide.Wire.Payload.Joint
end
