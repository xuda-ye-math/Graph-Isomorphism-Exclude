module

public import Isomorphism.LogSquared.LinkRAM.Support

@[expose] public section

/-! # No calls are issued by a compact irreducible job -/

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

variable {aa bb t : ℕ} (A : GI.LogSquared.Affine.Irreducible x.d k)
    (ha : GI.LogSquared.Affine.Priced A aa bb)
    (hg : g.measure ≤ Cost.extent x.j l ^ 10)
    (hp : rate l aa bb ≤ t)

theorem short (hs : Fits q k)
    (ok : spec (Equations.small q A hs).1.answer []) :
    Supported N h E P f e z extra (close go q A ha hg hp hs calls) spec :=
  ⟨fun _ h => (List.not_mem_nil h).elim,[],Local.Record.nil,ok⟩

theorem choose_case
    (next : Equations.Large go x.hd H k (Cost.workFee x.j t) calls)
    (ok : ∀ hs : Fits q k, spec (Equations.small q A hs).1.answer [])
    (rest : ∀ hl, Supported N h E P f e z extra (next q hl) spec) :
    Supported N h E P f e z extra (Equations.choose go A ha hg hp next q) spec := by
  unfold Equations.choose
  split
  · exact short N h E P f e z extra q spec A ha hg hp _ (ok _)
  · exact rest _

end GI.LogSquared.Wide.Wire.Job.Link
end
