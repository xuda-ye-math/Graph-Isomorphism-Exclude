module

public import Isomorphism.LogSquared.FrameRAM.LocalDetectAxis
public import Isomorphism.LogSquared.FrameRAM.LocalPartReader
public import GIReduce.LogSquared.Positions.TreeDualDetectFactor

@[expose] public section

/-! # The equality test for a simple factor is a scan of one centralizer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
open GI.LogSquared.Wide.Wire GI.Service
variable {g h : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}
open DualAxis.Detect

theorem Read.commutes (d : Read Γ a) (w : Member Γ S) (hg : Label Γ g) :
    Num Γ (fun i => bit (∀ y : S i, g i * y.val = y.val * g i)) := by
  let b := fun i => (a i).cut (S i)
  let n := fun i => (b i).order
  let x := fun z : Σ i, Fin (n i) => g z.1
  let y := fun z : Σ i, Fin (n i) => (S z.1).subtype ((b z.1).labels.rows.get z.2)
  let l := d.lift n
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hy := (w.pull inc).forget l (fun z => (b z.1).labels.rows.get z.2) (numbered _)
  exact every (fun i => (b i).labels) (w.rows d).count
    (fun i y => g i * (S i).subtype y = (S i).subtype y * g i)
    (Read.equalLabel (l.mul (g := x) (h := y) (hg.liftFin n) hy)
      (l.mul (g := y) (h := x) hy (hg.liftFin n)))

def Space.factorTable (q : Space) {p r : ℕ} (k : High q.G p r) (j : k.I) :
    Collapse k.E (k.T j) :=
  ⟨(q.cut k.E).labels,Detect.factor k j,Detect.surjective k j⟩

variable {p r : α → ℕ} {k : ∀ i, High (a i).G (p i) (r i)}

theorem Paired.factorTable (d : Paired Γ f) (hr : Num Γ r)
    {j : ∀ i, (k i).I} (hj : Num Γ (fun i =>
      Roster.rank ((a i).positions (k i)).after (j i))) :
    Collapse.Visible Γ (fun i => (a i).factorTable (k i) (j i)) := by
  have m := ((d.high hr k).cut d).toRead
  have q := d.liftAt hr hj
  refine ⟨m.order,?_⟩
  intro β Δ e inc x y hx hy
  let s := m.pull inc
  let X : ∀ i, ((a (e i)).cut (k (e i)).E).G := x
  let Y : ∀ i, ((a (e i)).cut (k (e i)).E).G := y
  have hx' : Label Δ X := hx
  have hy' : Label Δ Y := hy
  apply (s.commutes (q.pull inc) (s.mul (s.inv hx') hy')).congr
  intro i
  apply congrArg bit
  apply propext
  exact (Detect.kernel (k (e i)) (j (e i)) ((x i)⁻¹ * y i)).symm.trans
    (by rw [map_mul,map_inv,inv_mul_eq_one]; rfl)
end Local

end Node

end GI.LogSquared.FrameRAM
end
