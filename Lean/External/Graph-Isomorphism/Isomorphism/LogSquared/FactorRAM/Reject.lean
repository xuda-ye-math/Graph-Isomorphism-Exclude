module

public import Isomorphism.LogSquared.FactorRAM.Screen

@[expose] public section

/-! # Computing the failure bit for either small alternating group -/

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

variable {v : α → Atom.View} {s : ∀ i, List (v i).G} (h : ScanList Γ v s)
include h

namespace ScanList

theorem expanded (m : ℕ) (ok : ∀ i, fits (m := m) (v i) (s i)) :
    ScanList Γ v (fun i => listing (v i) (s i)) :=
  ⟨h.degree,Transversals.list_word v s h.degree h.data (Num.const Γ (m.factorial / 2))
    (fun i => (ok i).le)⟩

variable [∀ i, Finite (v i).G] (c : SmallAlt.Plan m) (hs : ∀ i, listGroup (s i) = ⊤)

theorem reject_fit (ok : ∀ i, fits (m := m) (v i) (s i)) :
    Num Γ (fun i => bit (c.search (v i).D (s i) (hs i) = none)) := by
  have l := h.expanded m ok
  apply cases_word (P := fun i => first (v i) (s i) = none) (l.miss l.seven)
  · apply (Num.const _ 1).ones.congr
    intro i
    exact congrArg ones (bit_true (empty c _ _ (hs i.val) (ok i.val) i.property)).symm
  let f := @Subtype.val α (fun i => first (v i) (s i) ≠ none)
  choose x hx using fun i : {i // first (v i) (s i) ≠ none} =>
    Option.ne_none_iff_exists'.mp i.property
  have a := l.reindex f
  have b := a.hit a.seven x hx
  have r := a.miss (a.three c x b)
  exact r.ones.congr (fun i => congrArg (fun p => ones (bit p))
    (propext (tested c _ _ (hs (f i)) (ok (f i)) (x i) (hx i)).symm))

theorem reject : Num Γ (fun i => bit (c.search (v i).D (s i) (hs i) = none)) := by
  apply cases_word (P := fun i => fits (m := m) (v i) (s i))
    (order_eq v h.degree s h.data (m.factorial / 2))
  · exact (h.reindex Subtype.val).reject_fit c (fun i => hs i.val) (fun i => i.property)
  apply (Num.const _ 1).ones.congr
  intro i
  exact congrArg ones (bit_true (wrong c _ _ (hs i.val) i.property)).symm

end ScanList

end Small

end GI.LogSquared.Wide.Wire.FactorPlay
end
