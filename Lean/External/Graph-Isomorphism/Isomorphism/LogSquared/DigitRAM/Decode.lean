module

public import Isomorphism.LogSquared.DigitRAM.Trial

@[expose] public section

/-! # Recovering ordered short rows from a numbered wreath coset -/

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


namespace Decode
open GI.RAM.QuarticProjection (localNumber)
variable {δ : α → ℕ} (t : ∀ i, TopQuestion (δ i))
    (hd : Num Γ (fun i => (t i).J.degree)) (hq : Num Γ (fun i => (t i).q))
include hd hq

theorem row (g : ∀ i, (t i).Source)
    (h : Scan.Table Γ (fun i => (t i).faithful (g i))) :
    ShortRead.Row Γ (fun i => Faithful.Packet.row (g i)) := by
  let q := fun i => (t i).q
  exact ⟨outer (fun i => localNumber (t i)) g hq h,
    local_table (α := Σ i, Fin (q i)) (fun y => localNumber (t y.1))
      (fun y => g y.1) Sigma.snd (hq.liftFin q) (hd.liftFin q)
      (Num.finIndex Γ q) (h.liftFin q)⟩

theorem rows (c : ∀ i, GeneratorCoset (t i).Source)
    (h : Word Γ (fun i => Pullback.coset (t i).faithful (c i))) :
    ShortRead.Rows Γ (fun i => Faithful.Packet.rows (c i)) := by
  let l := fun i => (c i).generators
  let k := fun i => (l i).length
  let f := fun i => ⇑(t i).faithful
  have hn := hq.add (hq.mul hd)
  obtain ⟨a,b⟩ := Pullback.parts (fun i => (t i).faithful) c hn h
  have e := Atom.Probe.entries (l := l) (f := f) a hn
  have u := row (Γ := Γ.bindFin k) (fun z => t z.1) (hd.liftFin k) (hq.liftFin k)
    (fun z => (l z.1).get z.2) e
  let n := fun i => ((l i).map Faithful.Packet.row).length
  let v := fun z : Σ i, Fin (n i) =>
    (⟨z.1,z.2.cast (List.length_map Faithful.Packet.row)⟩ : Σ i, Fin (k i))
  refine ⟨(Atom.Probe.count (l := l) (f := f) a).congr
    (fun i => (List.length_map Faithful.Packet.row).symm),?_,
    row t hd hq (fun i => (c i).rep) b⟩
  have y := u.pull (Δ := Γ.bindFin n) v id (fun _ _ => rfl)
  simpa only [Faithful.Packet.rows,v,l,List.get_eq_getElem,List.getElem_map,Fin.val_cast] using y

end Decode

end GI.LogSquared.DigitRAM.Fiber
end
