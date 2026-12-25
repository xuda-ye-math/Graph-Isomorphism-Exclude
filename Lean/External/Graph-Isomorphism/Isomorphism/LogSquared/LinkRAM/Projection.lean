module

public import Isomorphism.LogSquared.LinkRAM.Screen

@[expose] public section

/-! # Top lifts change the answer without adding a request -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Job.Link

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Tasks GI.Bound
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM (AuxWire)
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM
open GI.Faithful.Ordinary.Frame
open scoped IsMulCommutative GI.Faithful.Layer.Slice

universe i
variable {l w u a b m : ℕ} {x : Wire.Job} {main : GI.CFSG} {c : Rules}
    (N : Net.{i} x main c w u l a b m) (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)
    (z : x.OrdinaryAt l) (extra : N.X.Job → Prop)

local notation "go" => ordinaryCalls N h z

open Track Equations
variable {g : Internal x.d} {H : Frame g} {k work calls : ℕ}
    (q : GI.LogSquared.Affine.Raw.Item H x.hd)
    (spec : q.Reply → Script → Prop)

variable (r : Equations.Request q k) (ht : H.Exact) (ho : q.task.topOnly H) (fee : ℕ)

theorem pull_case (D : OnTop go q r ht ho work calls)
    (ok : Supported N h E P f e z extra D (fun y s => spec ((r.through ht ho).pull y) s)) :
    Supported N h E P f e z extra (Equations.pull go q r ht ho fee D) spec := by
  obtain ⟨keep,s,log,yes⟩ := ok
  refine ⟨keep,s,?_,?_⟩
  · simp only [Local.Reports,Local.Capture,Equations.pull,Query.requests,
      Query.requests_bind,List.append_nil]
    exact log
  · simp only [Equations.pull,Query.run,Query.run_bind]
    exact yes

variable (localCase : Equations.Active (F := H) (hd := x.hd) (ordinaryCalls N h z) k work calls)
    (top : TopCases (hd := x.hd) (ordinaryCalls N h z) ht k work calls)

theorem divide_case
    (high : ∀ ho : q.task.topOnly H, Supported N h E P f e z extra
      (top q r ho (r.large_top ht ho)) (fun y s => spec ((r.through ht ho).pull y) s))
    (low : ∀ ha, Supported N h E P f e z extra (localCase q r ha) spec) :
    Supported N h E P f e z extra (Equations.divide go ht fee localCase top q r) spec := by
  unfold Equations.divide
  split
  · exact (pull_case N h E P f e z extra q spec r ht _ fee _ (high _)).charge fee
  · exact ((low _).price (Nat.le_add_left work fee) le_rfl).charge fee

end GI.LogSquared.Wide.Wire.Job.Link
end
