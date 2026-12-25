module

public import Isomorphism.LogSquared.SyncRAM.Program

@[expose] public section

/-! # Identify the restored coset and the actual synchronized roster -/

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

variable {h : Host e} {main : GI.CFSG}
namespace Visit
variable (v : Visit h main)

abbrev key : h.extra.Job := .inr (.inr (.inr v.a))
abbrev node : h.tree.Node := .inr v.key
abbrev go := h.P.recall v.node

variable (c : GeneratorCoset v.q.Top)
open GI.Faithful.Ordinary.Frame.Enumeration

def scene : Scene h where
  n := v.q.chartDegree
  s := v.q.dimension
  H := v.q.Cover
  Q := v.q.Top
  I := v.q.a.labels
  C := v.q.C v.gate
  L := v.q.L v.gate
  B := v.q.basis v.gate
  copies := v.q.fiberRoots.length
  r := v.q.normalized v.gate c
  nodup := v.ordered
  gen := (v.q.roster v.gate).chartGens_eq v.q.rowView
  mask := v.q.chartMask v.gate c
  G := v.factors.Ambient
  K := v.q.child.problem.fullFactors v.q.a.system v.q.a.base
  q := GI.Abelian.Types.Projection.Rows.Roster.quotient v.q.rowView v.factors v.supported
  π := v.factors.top
  iso := v.factors.product
  valid := (v.q.roster v.gate).valid v.q.rowView v.factors v.supported v.kernels
  action := v.q.chartView_eq v.gate
  degree := Nat.le_add_right _ _
  linked := (v.q.roster v.gate).linked v.q.rowView v.factors v.supported v.kernels
  masked := (v.q.roster v.gate).masked v.q.rowView
  gamma := v.q.child.problem.sync_class v.q.a.system v.q.a.base v.q.child.pair
  onto := v.factors.top_onto
  moves := v.factors.moves
  uniform := fun _ _ => ⟨MulEquiv.refl _⟩
  U := v.q.child.problem.projectNumbered v.q.a.system
  top := rfl
  clip := v.clipped
  w := v.q.width
  hw := (v.q.roster v.gate).bounded v.q.rowView
  v := v.a.weights
  adm := v.a.admissible
  pos := v.a.positive
  node := v.node
  reach := v.a.visible_reached
  label := congrArg (fun z => z.label) v.a.visible_eq.symm
  small := v.a.mass_eq.le.trans v.a.parent.localMass
  mass := rfl
  gate := v.a.projectedGood (some c)
  full := fun hc => (v.q.roster v.gate).right_full v.q.rowView v.factors
    v.supported v.kernels v.q.diagonal v.q.child.frame.gens (v.q.completed c v.gate)
    (v.q.child.problem.restored_exact v.q.a.system v.q.a.base v.q.a.cells v.gate.1 c hc)
  normalized := fun _ => (v.q.roster v.gate).common v.q.rowView v.factors
    v.supported v.kernels v.q.diagonal v.q.child.frame.gens (v.q.completed c v.gate)
    v.q.child.frame.generated
    (v.q.child.problem.diagonal_onto v.q.a.system v.q.a.base v.q.child.pair)
  finish := v.q.reply v.gate c
  sound := fun hz ans ha _ => v.a.parent.problem.syncReply_good
    v.q.a.system v.q.a.base v.a.parent.pair v.a.relations v.gate.2 v.q.a.cells v.gate.1 c hz ans ha

variable (b : Budget h)
abbrev follow := v.a.next v.gate main h.x.hd h.U h.T b.a h.fee b.ordinary b.room b.one b.count v.go

theorem present :
    v.follow b (some c) = (v.scene c).program main b := rfl

end Visit

end GI.LogSquared.Wide.Wire.Payload.Joint
end
