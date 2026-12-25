module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackSeeds

@[expose] public section

/-! # Read generator actions and the forward shift from a common operator procedure -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan GI.FiniteAlgebra.ExtensionRows
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq
variable {x : α → PointBoard} {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {u : ∀ i, Stored (d i)}
    {w : ∀ i, ProductWork (u i)} (s : ∀ i, Setup (w i))

variable (l : ∀ i, Reached (d i)) (g : ∀ i, (l i).Batch)

theorem operators (a : Acts s Γ) (n : Num Γ (fun i => (x i).points.length))
    (gs : ∀ i, List (x i).D.lifted.ambient)
    (h : PermList Γ (fun i => (gs i).map (x i).fullAction)) :
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  let t := fun i => Coordinates.fromBasis (tower (s i).field (s i).basis)
  BlockRun.Operators (fun i => (t i).tests) gs
    (fun i z y => (Reached.space (u i)).action.act z y) Γ := by
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  refine ⟨Atom.Probe.count (l := gs) (f := fun i => (x i).fullAction) h,?_⟩
  intro β Δ e inc j hj
  exact a inc (fun i => (gs (e i)).get (j i)) (Atom.Probe.get
    (l := fun i => gs (e i)) (f := fun i => (x (e i)).fullAction)
    (h.weaken inc) (n.weaken inc) (i := j) hj)

theorem forward (a : Acts s Γ) (f : Arithmetic s Γ)
    (z : ∀ i, (x i).D.lifted.ambient) (hz : Scan.Table Γ (fun i => (x i).fullAction (z i))) :
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  BlockRun.Forward (fun i => (s i).basis) (fun i => (s i).field)
    (fun i => (Reached.space (u i)).move (z i) 1) Γ := by
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  unfold Arithmetic at f
  let t := fun i => tower (s i).field (s i).basis
  let ds := fun i => (Coordinates.fromBasis (t i)).tests
  let l := fun i => (Coordinates.fromBasis (t i)).gens
  let m := fun i => (l i).length
  have ht := f.1.mul f.2.size
  have hw := Nonunit.basis_rows t f.2.prime ht
  have hr := Elimination.all_rows (cs := ds) (xs := l) (Nonunit.basis_width t ht) hw
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have r := a inc (fun j => z j.1) (hz.weaken inc) (fun j => (l j.1).get j.2) hr
  unfold BlockRun.Forward
  apply Elimination.map_rows (cs := ds) (l := l)
    (fun i => ⇑((Reached.space (u i)).move (z i) 1)) (Elimination.count (cs := ds) (xs := l) hw)
  apply r.congr
  intro j
  simp [GI.Position.Batches.Context.move,ds,t]

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
