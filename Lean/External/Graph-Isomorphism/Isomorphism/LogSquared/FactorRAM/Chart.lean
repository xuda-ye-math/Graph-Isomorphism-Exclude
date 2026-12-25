module

public import Isomorphism.LogSquared.FactorRAM.Decision

@[expose] public section

/-! # Keeping the precise chart returned by the deterministic search -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.FactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.Cascade (allowance capacity)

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

abbrev dispatch := Factors.dispatch z.x.D z.x.h main z.he t r z.hd active narrow z.x.fee

abbrev marked (c : Chart z t) := Labels.alternating z.x.h z.x.D t r z.hd
  ((seed z t).letters c.large c.e) active narrow z.x.fee

theorem negative (h : ¬letters z t) :
    dispatch z t main r active narrow = merge z t main h := by
  unfold dispatch Factors.dispatch
  split
  · rename_i k hk e _
    exact (h ⟨k,hk,⟨e⟩⟩).elim
  rfl

theorem positive (c : Chart z t) :
    dispatch z t main r active narrow = marked z t r active narrow c := by
  unfold dispatch Factors.dispatch
  rw [show Factors.recognize (Joint.Section.ofJob z.x.D t).seed = _ from c.picked]

end Work

end GI.LogSquared.Wide.Wire.FactorPlay
end
