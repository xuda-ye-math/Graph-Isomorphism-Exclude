module

public import Isomorphism.LogSquared.RelativeRAM.Series.Abelian

@[expose] public section

/-! # Imposing the three constraints at each trial position -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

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

open GI.RAM.First.Quartic
variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
variable {v : ∀ i, Section (p i).x}

variable (k : Known Γ p) (h : Read Γ v) (yes : ∀ i, (v i).abelian)
    (a : ∀ i, Fin (v i).p.count) (g : ∀ i, (p i).x.H)
    (ha : Num Γ (fun i => (a i).val)) (hg : Scan.Table Γ (fun i => (p i).x.D.base.action (g i)))
    (j : ∀ i, (v i).L.Index) (hj : Num Γ (fun i => (j i).val))

abbrev Section.dest {x : Fiber} (z : Section x) (u : x.H) (t : z.L.Index) :=
  OrbitLayer.target z.L u t

include k h ha hg hj in
theorem constraints (b c : ∀ i, (v i).L.Index)
    (hb : Num Γ (fun i => (b i).val)) (hc : Num Γ (fun i => (c i).val)) :
    let l := fun i => LowerOps.conditions ((v i).job (yes i)) (a i)
      ((v i).dest (g i) (j i)) (b i) (c i)
    Plays Γ (fun i => (p i).x.X.log ((p i).x.conjunction (l i)))
      (fun i => (p i).x.result ((p i).x.conjunction (l i))) := by
  intro l
  have data := lifts k h yes
  let z := fun i => (v i).job (yes i)
  have hg' : Scan.Table Γ (fun i => (z i).v (g i)) := hg
  have ht := LowerOps.Data.target (z := z) data (u := g) (j := j) hg' hj
  have enc := LowerOps.Data.constraints (z := z) data (a := fun i => a i) (u := fun i => (v i).dest (g i) (j i))
    (i := fun i => b i) (j := fun i => c i) ha ht hb hc
  apply impose h.scope (k.coords.meets k.wire) l (Num.const Γ 3)
  intro β Δ e inc t hz
  apply Word.congr (First.Listed.Merge.entry_word (h.scope.degree.weaken inc)
    (enc.weaken inc) hz)
  intro i
  exact First.Listed.Merge.entry_eq (p (e i)).x.D.base (l (e i)) (t i)

end GI.LogSquared.Wide.Wire.RelativeCascade
end
