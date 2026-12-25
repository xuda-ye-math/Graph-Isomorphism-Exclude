module

public import Isomorphism.LogSquared.LinkRAM.Short

@[expose] public section

/-! # Only an unresolved probe passes control to the residual procedure -/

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

theorem probe (hl : ¬ Fits q k) (next : Equations.Remaining go x.hd H k work calls)
    (ok : ∀ a, (screen q).out = .inl a → spec a.answer [])
    (rest : ∀ t, (screen q).out = .inr t →
      Supported N h E P f e z extra (next q (Equations.request q ⟨hl,t.2.down⟩ t.1)) spec) :
    Supported N h E P f e z extra (screenResult go q hl next) spec := by
  unfold screenResult
  split
  · exact ⟨fun _ g => (List.not_mem_nil g).elim,[],Local.Record.nil,ok _ (by assumption)⟩
  · exact rest _ (by assumption)

variable {aa bb t : ℕ} (A : GI.LogSquared.Affine.Irreducible x.d k)
    (ha : GI.LogSquared.Affine.Priced A aa bb)
    (hg : g.measure ≤ Cost.extent x.j l ^ 10)

theorem route_case (next : Equations.Remaining go x.hd H k (Cost.workFee x.j t) calls)
    (short : ∀ hs : Fits q k, spec (Equations.small q A hs).1.answer [])
    (ok : ¬ Fits q k → ∀ a, (screen q).out = .inl a → spec a.answer [])
    (rest : ∀ (hl : ¬ Fits q k) t, (screen q).out = .inr t →
      Supported N h E P f e z extra (next q (Equations.request q ⟨hl,t.2.down⟩ t.1)) spec) :
    Supported N h E P f e z extra (Equations.route go A ha hg next q) spec := by
  unfold Equations.route
  apply choose_case N h E P f e z extra q spec A ha hg _ _ short
  intro hl
  exact ((probe N h E P f e z extra q spec hl next (ok hl) (rest hl)).charge
    (units q)).price (Equations.allowance q hg) le_rfl

end GI.LogSquared.Wide.Wire.Job.Link
end
