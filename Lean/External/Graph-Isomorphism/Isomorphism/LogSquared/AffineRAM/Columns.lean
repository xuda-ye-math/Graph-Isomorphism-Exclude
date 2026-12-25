module

public import Isomorphism.LogSquared.AffineRAM.Linear
public import GIMachine.Quartic.Affine.Seed.Wreath
public import GIMachine.Quartic.Affine.Induced.Projected

@[expose] public section

/-! # Two permutation columns from one ordered generator list -/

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

theorem columns :
    PermList Γ (fun i => (u i).M.gens.map (rows main (u i) (w i)).action.toPerm) ∧
    PermList Γ (fun i => (u i).M.gens.map (rows main (u i) (w i)).diagonal) := by
  let l := fun i => (u i).M.gens
  let k := fun i => (l i).length
  have n := Atom.Probe.count (l := l) (f := fun i => (u i).u) hw.seed.perms
  have d := hw.pull (Δ := Γ.bindFin k) Sigma.fst some (fun _ _ => rfl)
  have p := Atom.Probe.entries (l := l) (f := fun i => (u i).u) hw.seed.perms hw.seed.degree
  have col := d.action main (fun z => (l z.1).get z.2) p
  refine ⟨Atom.Probe.mapTables (l := l) (fun i => (rows main (u i) (w i)).action.toPerm) n col,?_⟩
  apply Atom.Probe.mapTables (l := l) (fun i => (rows main (u i) (w i)).diagonal) n
  let q := fun z : Σ i, Fin (k i) => size main (u z.1) (w z.1)
  exact Seed.numbered (Γ := Γ.bindFin k) (n := q) (q := q)
    (fun z => (rows main (u z.1) (w z.1)).induce ((l z.1).get z.2))
    (d.count main) (d.count main) col (Word.liftFin col q)

end Render
end Linear

end GI.LogSquared.ProjectionRAM.ModuleStep
end
