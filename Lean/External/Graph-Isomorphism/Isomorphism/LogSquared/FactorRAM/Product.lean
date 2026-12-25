module

public import Isomorphism.LogSquared.FactorRAM.Tail

@[expose] public section

/-! # Ordered row products in the faithful domain -/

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

open GI.Sift GI.Abelian.Realize
namespace Transversals

variable (v : α → Atom.View) (s : ∀ i, List (v i).G)
    (hn : Num Γ (fun i => (v i).n))
    (hs : PermList Γ (fun i => (s i).map (v i).act))
include hn hs

theorem product (t : ∀ i, List (v i).G)
    (ht : PermList Γ (fun i => (t i).map (v i).act)) :
    PermList Γ (fun i => ((s i ×ˢ t i).map (fun p => p.1 * p.2)).map (v i).act) := by
  let k := fun i => (s i).length
  have rows := Atom.Probe.product_row (fun z : Σ i, Fin (k i) => v z.1)
    (fun z => t z.1) (fun z => (s z.1).get z.2) (hn.liftFin k) (ht.liftFin k)
    (Atom.Probe.read v s hn hs)
  apply Word.congr (Atom.Probe.collect (l := s) (fun i g =>
    (t i).map (fun u => (v i).act (g*u))) (Atom.Probe.length v s hs) rows)
  intro i
  simp only [SProd.sprod,List.product,List.map_flatMap,List.map_map,Function.comp_def]

theorem row_list (j : ∀ i, Fin (v i).D.points.length)
    (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => (row (v i) (s i) (v i).D.points (j i)).map (v i).act) :=
  Atom.Strip.orbitAt v s (fun i => (v i).D.points) j hn hs
    (Atom.Pointwise.all_points v hn) hj

end Transversals

end GI.LogSquared.Wide.Wire.FactorPlay
end
