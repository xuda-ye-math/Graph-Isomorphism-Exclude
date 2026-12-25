module

public import Isomorphism.LogSquared.RelativeRAM.Power.Receive

@[expose] public section

/-! # Reading all diagonal choices before projection -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.RAM.QuarticProjection.Listed.Anchor (local_table)
variable {a : α → Crossing}

theorem all_entries (g : ∀ i, (a i).Source)
    (hs : Num Γ (fun i => (a i).x.s)) (hq : Num Γ (fun i => (a i).q))
    (hg : Scan.Table Γ (fun i => (a i).action (g i))) :
    PermList Γ (fun i => (List.finRange (a i).q).map fun j =>
      (a i).x.D.base.action ((g i).base j)) := by
  let l := fun i => List.finRange (a i).q
  let k := fun i => (l i).length
  have n : Num Γ k := hq.congr fun _ => List.length_finRange.symm
  apply Atom.Probe.mapTables (l := l) (n := fun i => (a i).x.s)
    (fun i j => (a i).x.D.base.action ((g i).base j)) n
  apply local_table (q := fun t : Σ i, Fin (k i) => (a t.1).q)
    (fun t => (a t.1).x.D.base) (fun t => g t.1) (fun t => (l t.1).get t.2)
    (hq.liftFin k) (hs.liftFin k) _ (hg.liftFin k)
  exact (Num.finIndex Γ k).congr fun t => by simp [k,l]

theorem diagonal_list (l : ∀ i, List (a i).Source) (j : ∀ i, Fin (a i).q)
    (hs : Num Γ (fun i => (a i).x.s)) (hq : Num Γ (fun i => (a i).q))
    (hl : PermList Γ (fun i => (l i).map (a i).action)) :
    PermList Γ (fun i => ((Diagonal.letters (l i)).map (Shared.read (j i))).map
      (a i).x.D.base.action) := by
  let k := fun i => (l i).length
  let f := fun i => ⇑(a i).action
  have hn := Atom.Probe.count (l := l) (f := f) hl
  have hx := Atom.Probe.entries (l := l) (f := f) hl (hq.add (hq.mul hs))
  have h := all_entries (Γ := Γ.bindFin k) (a := fun t => a t.1)
    (fun t => (l t.1).get t.2) (hs.liftFin k) (hq.liftFin k) hx
  have list := Atom.Probe.collect (l := l) (n := fun i => (a i).x.s)
    (fun i g => (List.finRange (a i).q).map fun j => (a i).x.D.base.action (g.base j)) hn h
  refine Word.congr list ?_
  intro i
  dsimp only
  simp only [Diagonal.letters,List.map_flatMap,List.map_map,Function.comp_def]
  rfl

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
