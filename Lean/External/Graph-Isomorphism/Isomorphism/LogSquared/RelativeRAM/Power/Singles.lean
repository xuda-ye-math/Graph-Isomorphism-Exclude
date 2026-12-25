module

public import Isomorphism.LogSquared.RelativeRAM.Power.Match

@[expose] public section

/-! # Writing the single-coordinate generators of every matched cell -/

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
variable {b : α → Board}

theorem singleton (j : ∀ i, (b i).Point) (g : ∀ i, (b i).x.H)
    (hs : Num Γ (fun i => (b i).x.s)) (hn : Num Γ (fun i => (b i).n))
    (hj : Num Γ (fun i => (j i).val)) (hg : Scan.Table Γ (fun i => (b i).R.action (g i))) :
    Scan.Table Γ (fun i => (b i).action (Wreath.singleMap _ _ (j i) (g i))) := by
  let n := fun i => (b i).n
  apply ShortRead.row_table (q := n) (fun i => (b i).R)
    (fun i => Wreath.singleMap _ _ (j i) (g i)) hs hn
  refine ⟨Scan.Table.identity hn,?_⟩
  apply (Word.iteEq (Num.finIndex Γ n) (hj.liftFin n) (hg.liftFin n)
    (Scan.Table.identity (hs.liftFin n))).congr
  intro t
  change (if t.2.val = (j t.1).val then _ else _) =
    (Codec.permutation _).put ((b t.1).R.action
      (Pi.mulSingle (M := fun _ => (b t.1).x.H) (j t.1) (g t.1) t.2))
  by_cases he : t.2 = j t.1
  · simp [he]
  simp [Pi.mulSingle_eq_of_ne he,show t.2.val ≠ (j t.1).val from fun h => he (Fin.ext h)]

namespace ScanGrid
variable {b : α → Board} (h : ScanGrid Γ b)
include h

variable (v : ∀ i, (b i).Match) (hv : Scan.Table Γ (fun i => (b i).key (v i)))
include hv

theorem one (j : ∀ i, (b i).Point) (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => (((v i).matched (j i)).generators.map
      (Wreath.singleMap (b i).x.H _ (j i))).map (b i).action) := by
  let l := fun i => ((v i).matched (j i)).generators
  let n := fun i => (l i).length
  let f := fun i => ⇑(b i).R.action
  have p := (Pullback.parts (fun i => (b i).R.action)
    (fun i => (v i).matched (j i)) h.size (h.matched v hv j hj)).1
  have el := Atom.Probe.entries (l := l) (f := f) p h.size
  have t := singleton (b := fun t : Σ i, Fin (n i) => b t.1) (fun t => j t.1)
    (fun t => (l t.1).get t.2) (h.size.liftFin n) (h.count.liftFin n) (hj.liftFin n) el
  simp only [List.map_map]
  exact Atom.Probe.mapTables (l := l) (n := fun i => (b i).degree)
    (fun i g => (b i).action (Wreath.singleMap _ _ (j i) g))
    (Atom.Probe.count (l := l) (f := f) p) t

end ScanGrid

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
