module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Track

@[expose] public section

/-! # One letter in the aligned block of a multirow job -/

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

open GI.RAM.First.Quartic GI.RAM.ShortRead
open GI.Graph.FirstPlans.Frame.Layers (columns header)
open GI.RAM.First.Direct.Coordinate
open GI.Tables.Label.Columns
variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

namespace Data
variable (h : Data Γ p y)
include h

variable (c : ∀ i, Work.Chart (p i) (y i))
    (a : ∀ i, 1 < (y i).degree)

theorem entry (g : ∀ i, (Work.part (p i) (y i)).acting)
    (hg : Scan.Table Γ (fun i => (p i).x.D.base.action (g i).val))
    (x : ∀ i, Fin ((Work.seed (p i) (y i)).reps.length * (c i).m))
    (hx : Num Γ (fun i => (x i).val)) :
    Num Γ (fun i => (((c i).col (p i) (y i) (a i)).points.act (x i) (g i)).val) := by
  let w := fun i => Work.seed (p i) (y i)
  let j := fun i => column (x i)
  let t := fun i => normalizer (w i) (j i) (g i).val
  have b := (h.chart c).1
  obtain ⟨hj,hp⟩ := coordinates x b hx
  obtain ⟨hk,ht⟩ := h.track j hj (fun i => (g i).val) hg
  have q := h.turn c t ht (fun i => Direct.Coordinate.fixes (w i) (j i) (g i).val)
  have hq := q.apply (j := fun i => point (x i)) hp
  apply (tag_num (j := fun i => index (w i) (j i) (g i).val) b hk hq).congr
  exact fun i => congrArg Fin.val ((c i).realizes (p i) (y i) (a i) (g i) (x i)).symm

theorem points (g : ∀ i, (Work.part (p i) (y i)).acting)
    (hg : Scan.Table Γ (fun i => (p i).x.D.base.action (g i).val)) :
    Scan.Table Γ (fun i => ((c i).col (p i) (y i) (a i)).points.toPerm (g i)) := by
  let n := fun i => (Work.seed (p i) (y i)).reps.length * (c i).m
  have hi : Scan.Table Γ (fun i => (p i).x.D.base.action ((g i)⁻¹).val) :=
    Word.congr (hg.inv h.size) (fun _ => by simp only [Subgroup.coe_inv,map_inv])
  apply Scan.table (h.seeded.count.mul (h.chart c).1)
  have b := h.pull (e := Sigma.fst) (Δ := Γ.bindFin n) ⟨some,fun _ _ => rfl⟩
  exact b.entry (fun z => c z.1) (fun z => a z.1) (fun z => (g z.1)⁻¹) (hi.liftFin n)
    Sigma.snd (Num.finIndex Γ n)

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
