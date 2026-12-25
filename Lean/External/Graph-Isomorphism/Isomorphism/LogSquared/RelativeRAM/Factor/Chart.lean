module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Decision

@[expose] public section

/-! # Keeping the precise chart returned by the deterministic search -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeFactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeCascade (allowance capacity)

open GI.Abelian.Realize GI.Height.Compute GI.Tables.Label.Decode
namespace Work
variable (z : Problem) (t : Request z)

variable (main : GI.CFSG) (r : Rates) (active : 1 < t.degree)
    (narrow : Tables.Fixed.Factor.ShortPower t.B t.U z.x.X.N)


structure Chart where
  m : ℕ
  large : 7 ≤ m
  e : (seed z t).T ≃* Alt m
  picked : Factors.recognize (seed z t) = .letters large e

theorem chart (h : letters z t) : Nonempty (Chart z t) := by
  cases pick : Factors.recognize (seed z t) with
  | letters hv e => exact ⟨⟨_,hv,e,pick⟩⟩
  | other ha => exact (ha h).elim

abbrev dispatch := VisibleTable.dispatch z.x.D z.x.h z.x.fee main z.he t z.x.hi t.fixed r z.hd z.x.hk narrow active

abbrev marked (c : Chart z t) := OneSided.alternating z.x.D t t.fixed z.hd z.x.hk
  ((seed z t).letters c.large c.e) active z.x.h r narrow z.x.fee

theorem negative (h : ¬letters z t) :
    dispatch z t main r active narrow = merge z t main h := by
  unfold dispatch VisibleTable.dispatch
  split
  · rename_i k hk e _
    exact (h ⟨k,hk,⟨e⟩⟩).elim
  rfl

theorem positive (c : Chart z t) :
    dispatch z t main r active narrow = marked z t r active narrow c := by
  unfold dispatch VisibleTable.dispatch
  rw [show Factors.recognize (Joint.Section.ofJob z.x.D t).seed = _ from c.picked]

end Work

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
