module

public import Isomorphism.LogSquared.CentralRAM.Distinct

@[expose] public section

/-! # Locate the exact row of a conjugate using the retained lifts -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3200
set_option maxHeartbeats 650000
namespace Abelian
open GI.FiniteAlgebra.Transport
variable (U : N.AbelianLayer K)

section One
variable [Nontrivial N.V] (he : IsField (N.action.intertwiners ⊤))

theorem card : (roster U he).points.length = (distinct U).length := by
  rw [distinct_map,List.length_map]

def preimage (i : (roster U he).Index) := (distinct U).get (i.cast (card U he))

theorem image (i : (roster U he).Index) :
    (roster U he).atRow i = N.action.left.rangeRestrict (preimage U he i) := by
  have e := List.getElem_of_eq (distinct_map U he) i.isLt
  rw [List.getElem_map] at e
  exact e

theorem at_row (g : N.G) (i j : (roster U he).Index) :
    N.action.left.rangeRestrict (preimage U he j) =
      N.action.left.rangeRestrict (twist (preimage U he i) g⁻¹) ↔
      j = (Central.abelian U he).val.map g i := by
  let _ := valueEq N
  change _ ↔ j = (roster U he).action.toPerm g i
  rw [← move (N := N),← image U he,← image U he,← (roster U he).equivariant,
    RightAction.toPerm_apply]
  exact (roster U he).injective.eq_iff

end One

variable {ι δ m : α → ℕ} [∀ i, Fact (ι i).Prime] {Y : α → Type} [∀ i, Fintype (Y i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (ι i) (Y i) (δ i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
variable [∀ i, Nontrivial (M i).V]
    (he : ∀ i, IsField ((M i).action.intertwiners ⊤))
    {H : ∀ i, (M i).NormalNode} (A : ∀ i, (M i).AbelianLayer (H i))
    (hc : PermList Γ (fun i => (distinct (A i)).map (u i)))

include hc

theorem count : Num Γ (fun i => (roster (A i) (he i)).points.length) :=
  (Atom.Probe.count (l := fun i => distinct (A i)) (f := fun i => u i) hc).congr
    fun i => (card (A i) (he i)).symm

include h
theorem access (b : ∀ i, (roster (A i) (he i)).Index)
    (hb : Num Γ (fun i => (b i).val)) :
    Scan.Table Γ (fun i => u i (preimage (A i) (he i) (b i))) :=
  Atom.Probe.get (l := fun i => distinct (A i)) (f := fun i => u i) hc h.degree
    (i := fun i => (b i).cast (card (A i) (he i))) hb

end Abelian

end GI.LogSquared.CentralRAM
end
