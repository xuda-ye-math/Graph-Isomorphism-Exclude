module

public import Isomorphism.LogSquared.FactorRAM.Search

@[expose] public section

/-! # Separating the order screen from the two first-match tests -/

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

open GI.Abelian.Realize

open GI.Quartic.Large.Linear.Engine.Order (binary_order)
open GI.RAM.First.Quartic.Inflation.Affine.Principal (equal_num)

namespace Small

open GI.Tables.Label.Decode
open GI.RAM.First.Atom.General.Paired (view)

variable {m : ℕ}

variable (c : SmallAlt.Plan m) (v : Atom.View) (s : List v.G)

abbrev listing := ChainElements.read (ChainElements.chain v.D s)
abbrev first := (listing v s).find? SmallAlt.sevenTest
abbrev second (x : v.G) := (listing v s).find? (c.trial v.D x)
abbrev fits := v.D.order s = m.factorial / 2

variable [Finite v.G] (hs : listGroup s = ⊤)

theorem wrong (h : ¬fits (m := m) v s) : c.search v.D s hs = none := by
  unfold SmallAlt.Plan.search
  exact dite_eq_right h

theorem empty (h : fits (m := m) v s) (e : first v s = none) :
    c.search v.D s hs = none := by
  unfold SmallAlt.Plan.search
  have ho : Sift.order (ChainElements.chain v.D s) = m.factorial / 2 := h
  unfold first listing at e
  simp only [dite_eq_left ho,e]

theorem tested (h : fits (m := m) v s) (x : v.G) (e : first v s = some x) :
    c.search v.D s hs = none ↔ second c v s x = none := by
  have ho : Sift.order (ChainElements.chain v.D s) = m.factorial / 2 := h
  unfold first listing at e
  unfold second listing
  unfold SmallAlt.Plan.search
  simp only [dite_eq_left ho,e]
  split <;> simp_all

end Small

end GI.LogSquared.Wide.Wire.FactorPlay
end
