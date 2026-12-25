module

public import Isomorphism.LogSquared.AffineRAM.Grid

@[expose] public section

/-! # Read each displacement pair and return the independent coset -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem Positive Leaf)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}
    {K : GI.LogSquared.Cyclic.Block}

open GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open GI.RAM.Quartic
open GI.LogSquared.Affine (Rows)
open GI.LogSquaredBudget (domain domain_le product sum power)
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

namespace Linear
variable (L : Linear K j) (main : GI.CFSG) (u : Leaf j) (o : Origin u) (w : u.x.Seed)

open GI.RAM.First.Quartic.Inflation.Affine
namespace Render
variable {u : α → Leaf j} (o : ∀ i, Origin (u i)) (w : ∀ i, (u i).x.Seed)
    (h : reading Γ u) (hw : Marked.Data Γ (fun i => marked (u i) (w i)))
include hw

include h

theorem cells :
    Batch.Pairs Γ (fun i => L.script main (u i) (o i) (w i))
      (fun i a b => Meet.tag ((L.grid main (u i) (o i) (w i)).cell a b)) := by
  intro β Δ e r he a b ha hb
  have g := h.change (Δ := Δ) e r he
  have k := hw.pull (Δ := Δ) e r he
  let v := fun i => (rows main (u (e i)) (w (e i))).source (a i)
  let t := fun i => (rows main (u (e i)) (w (e i))).target (b i)
  apply (L.play (fun i => u (e i)) (fun i => o (e i)) g v t
    (k.vectors main g.data a ha).1 (k.vectors main g.data b hb).2).finish
  intro γ f z
  let x := e ∘ f
  have q := hw.pull (Δ := Δ.reindex f) x r (fun i y => he i (f y))
  have s := h.change (Δ := Δ.reindex f) x r (fun i y => he i (f y))
  apply (Induced.projected s.data (fun i => (u (x i)).view)
    (fun i => (rows main (u (x i)) (w (x i))).action.toPerm)
    (q.count main) (columns main (fun i => w (x i)) q).1
    (fun i => (L.entry (u (x i)) (o (x i)) (v (f i)) (t (f i))).answer) z).congr
  exact fun i => congrArg Meet.tag
    ((rows main (u (x i)) (w (x i))).cell (L.entry (u (x i)) (o (x i))) (a (f i)) (b (f i))).symm

theorem table : Plays Γ (fun i => L.batch main (u i) (o i) (w i))
    (fun i => Meet.tag ((rows main (u i) (w i)).allowed (L.entry (u i) (o i)))) := by
  apply (independent (fun i => L.grid main (u i) (o i) (w i)) (fun _ => rfl) (hw.count main)
    (hw.count main) (fun i => L.script main (u i) (o i) (w i))
    (cells L main o w h hw)).congr (fun _ => rfl)
  intro i
  apply congrArg Meet.tag
  unfold Seed.independent Rows.allowed grid
  split
  next h =>
    split
    · rfl
    next τ ht => cases h.symm.trans ht
  next σ h =>
    split
    next ht => cases h.symm.trans ht
    next τ ht =>
      obtain rfl := Option.some.inj (h.symm.trans ht)
      rfl

end Render
end Linear

end GI.LogSquared.ProjectionRAM.ModuleStep
end
