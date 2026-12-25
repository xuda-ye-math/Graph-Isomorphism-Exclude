module

public import Isomorphism.LogSquared.DigitRAM.Inner

@[expose] public section

/-! # From physical chart cells to a charged diagonal comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM.Fiber
open GI.Vector.Affine GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.Faithful
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Vector.Affine.Frame.Coordinate
open GI.LogSquared.ScalarTable
variable {p d r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (A : Central.Pack N.initial Chief.tablePower r)
    (hs : N.action.Simple) (x : N.VectorPair)
set_option maxRecDepth 3500
set_option maxHeartbeats 700000

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}

open GI.LogSquared.Wide.Change GI.LogSquared.ProjectionRAM
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.QuarticProjection.Inflation.Chief (outer)
open GI.RAM.QuarticProjection.Listed.Anchor (local_table)
open GI.RAM.First.Quartic.LabelScheme
open GI.Quartic.Large.Linear


namespace Site
variable {s : α → Site j r} (h : Shown Γ s)
    {w : ∀ i, Tables.Input (s i).u.M.G} (hw : ∀ i, (w i).rows ≤ (s i).k)
    (a : GI.RAM.First.Quartic.Inflation.Affine.Terminal.Rendered Γ
      (fun i => (s i).u.u) (fun i => (s i).u.M.gens) w)

include a in
theorem cells :
    Word Γ (fun i => GI.RAM.First.Quartic.Inflation.Affine.Seed.matrix (s i).R (w i).grid) := by
  let n := fun i => (w i).rows
  let k := fun z : Σ i, Fin (n i) => n z.1
  unfold GI.RAM.First.Quartic.Inflation.Affine.Seed.matrix Tables.Packet.matrixCodec
  apply Restrict.vector_word a.count
  apply Restrict.vector_word (a.count.liftFin n)
  exact a.entry ((Γ.bindFin n).bindFin k) (fun z => z.1.1) (fun i => some (some i))
    (fun _ _ => rfl) (fun z => z.1.2) Sigma.snd
    ((Num.finIndex Γ n).liftFin k) (Num.finIndex (Γ.bindFin n) k)

include a h

theorem Shown.layout : MatrixJob.Layout Γ (fun i => (s i).inner (w i) (hw i)) := by
  refine ⟨h,h.data.data.degree,a.count,h.data.data.perms,?_,cells a⟩
  let l := fun i => (s i).u.M.gens
  let n := fun i => (l i).length
  let m := fun z : Σ i, Fin (n i) => (w z.1).rows
  let u := fun i => ⇑(s i).u.u
  let g := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  have b := Atom.Probe.entries (l := l) (f := u) h.data.data.perms h.data.data.degree
  have o := Atom.Probe.entries (l := l) (f := fun i => ⇑(w i).action.toPerm) a.labels a.count
  have t := row_table (Γ := Γ.bindFin n) (fun z => (s z.1).R)
    (fun z => Tables.diagonal (w z.1).action (g z)) (h.data.data.degree.liftFin n)
    (a.count.liftFin n) ⟨o,b.liftFin m⟩
  exact Atom.Probe.mapTables (l := l)
    (fun i => ⇑(((s i).inner (w i) (hw i)).act.comp (Tables.diagonal (w i).action)))
    (Atom.Probe.count (l := l) (f := u) h.data.data.perms) t

end Site

end GI.LogSquared.DigitRAM.Fiber
end
