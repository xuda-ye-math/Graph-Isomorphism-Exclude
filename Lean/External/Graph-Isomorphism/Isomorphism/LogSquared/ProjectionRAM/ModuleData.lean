module

public import Isomorphism.LogSquared.ProjectionRAM.Pair

@[expose] public section

/-! # Compute the bounded frame and retain its original representative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Layer
open GI.RAM.QuarticProjection
variable {q : α → One j}
open GI.Faithful.Inflated
open GI.RAM.First.Quartic.LabelStack (frames)
open GI.RAM.QuarticProjection.Inflation (row plan slice)
variable {x : One j}
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
open GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine (Call Valid)
open scoped IsMulCommutative GI.Faithful.Layer.Slice
namespace ModuleStep
attribute [local instance] Call.v
variable {K : GI.LogSquared.Cyclic.Block}
open GI.Quartic.Large.Linear.Engine.Affine (model index arg input inside fixed_one)
variable {y : ∀ i, Site (q i)} (v : ∀ i, (y i).B.VectorLayer (y i).U)
    (h : Site.Read Γ y)
include h

theorem prepare : Inputs Γ (fun i => (call (y i) (v i)).problem) := by
  have a := h.given.given
  let c := fun i => call (y i) (v i)
  have m := Engine.Pairs.points (fun i => (q i).x) a.n
  have w := Engine.Affine.argument (x := fun i => (q i).x)
    (z := fun i => (y i).z.data) a h.pairs
  obtain ⟨hg,hr⟩ := Pullback.parts (fun i => Wreath.square (q i).x.t.faithful)
    (fun i => (c i).a) (m.add m) w
  have z := Engine.Affine.chart (x := fun i => (q i).x)
    (B := fun i => (y i).B) (U := fun i => (y i).U) a h.ends.1 h.ends.2 v
  have r := z.input_word (v := v) (p := fun i => (c i).a)
    (fun i => (y i).hb) (fun i => (c i).e) hg hr
  exact ⟨a.degree,a.scale,h.given.bound.put.append r⟩

theorem saved :
    Scan.Table Γ (fun i => Wreath.square (q i).x.t.faithful (call (y i) (v i)).a.rep) := by
  have a := h.given.given
  have m := Engine.Pairs.points (fun i => (q i).x) a.n
  exact (Pullback.parts (fun i => Wreath.square (q i).x.t.faithful)
    (fun i => (call (y i) (v i)).a) (m.add m) (Engine.Affine.argument
      (x := fun i => (q i).x) (z := fun i => (y i).z.data) a h.pairs)).2

end ModuleStep

end GI.LogSquared.ProjectionRAM
end
