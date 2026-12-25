module

public import Isomorphism.LogSquared.RelativeRAM.Power.Singles

@[expose] public section

/-! # The restricted left operand from all accepted row permutations -/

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
namespace ScanGrid
variable {b : α → Board} (h : ScanGrid Γ b)
include h

variable (v : ∀ i, (b i).Match) (hv : Scan.Table Γ (fun i => (b i).key (v i)))
include hv

theorem singles : PermList Γ (fun i => (Star.singles (v i)).map (b i).action) := by
  let l := fun i => List.finRange (b i).n
  let k := fun i => (l i).length
  have n : Num Γ k := h.count.congr fun _ => List.length_finRange.symm
  have sub := h.pull (e := Sigma.fst) (Δ := Γ.bindFin k) ⟨some,fun _ _ => rfl⟩
  have w := sub.one (fun t => v t.1) (hv.liftFin k) (fun t => (l t.1).get t.2)
    ((Num.finIndex Γ k).congr fun t => by simp [l,k])
  have c := Atom.Probe.collect (l := l) (n := fun i => (b i).degree)
    (fun i j => (((v i).matched j).generators.map
      (Wreath.singleMap (b i).x.H _ j)).map (b i).action) n w
  exact Word.congr c fun i => by simp only [Star.singles,List.map_flatMap,l]

variable (l : ∀ i, List (b i).U) (hl : PermList Γ l)
include hl

theorem differences : PermList Γ (fun i => ((b i).accept (l i)).map
    fun g => (b i).action (g.coset.rep * (v i).coset.rep⁻¹)) := by
  let w := fun i => (b i).accept (l i)
  let n := fun i => (w i).length
  let f := fun i => (b i).key
  have p := h.allowed l hl
  have e := Atom.Probe.entries (l := w) (f := f) p h.count
  have k := h.pull (e := Sigma.fst) (Δ := Γ.bindFin n) ⟨some,fun _ _ => rfl⟩
  have each := k.rep (fun j => (w j.1).get j.2) e
  have m := each.mul (((h.rep v hv).inv h.degree).liftFin n) k.degree
  apply Atom.Probe.mapTables (l := w) (n := fun i => (b i).degree)
    (fun i g => (b i).action (g.coset.rep * (v i).coset.rep⁻¹))
    (Atom.Probe.count (l := w) (f := f) p)
  exact Word.congr m fun j => by simp only [Board.emit,map_mul,map_inv]

theorem left : Word Γ (fun i => Pullback.coset (b i).action (Star.left (v i) (l i))) := by
  apply (Word.append ((h.singles v hv).append (h.differences v hv l hl)) (h.rep v hv)).congr
  intro i
  simp only [Pullback.coset,Star.left,Star.gens,GeneratorCoset.project,List.map_append,
    List.map_map,Function.comp_def]
  rfl

end ScanGrid

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
