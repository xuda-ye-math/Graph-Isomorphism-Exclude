module

public import Isomorphism.LogSquared.CentralRAM.Orbits
public import GIMachine.First.Affine.Chart.Letters.Last

@[expose] public section

/-! # Compute the ordered union of the conjugate orbits -/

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

def spread : List N.G := (representatives (N := N) U).flatMap (Abelian.orbit (N := N) U)

def distinct :=
  let _ := valueEq N
  GI.RAM.First.Affine.Chart.Letters.Last.keep N.action.left.rangeRestrict (spread U)

def roster [Nontrivial N.V] (he : IsField (N.action.intertwiners ⊤)) :=
  let _ := valueEq N
  let _ := tensorEq N
  Central.roster N.action U.upper.group N.gens (cap N) (xs (N := N) U) he N.generated (Abelian.bound (N := N) U he)

theorem distinct_map [Nontrivial N.V] (he : IsField (N.action.intertwiners ⊤)) :
    (roster U he).points = (distinct U).map N.action.left.rangeRestrict := by
  let _ := valueEq N
  let _ := tensorEq N
  change ((representatives U).flatMap (Central.images N.action U.upper.group N.gens
    (cap N))).dedup = _
  rw [distinct,GI.RAM.First.Affine.Chart.Letters.Last.map,spread,List.map_flatMap]
  simp only [orbit_map U]

variable {ι δ m : α → ℕ} [∀ i, Fact (ι i).Prime] {Y : α → Type} [∀ i, Fintype (Y i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (ι i) (Y i) (δ i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
variable [∀ i, Nontrivial (M i).V]
    (he : ∀ i, IsField ((M i).action.intertwiners ⊤))
    {H : ∀ i, (M i).NormalNode} (A : ∀ i, (M i).AbelianLayer (H i))
    (ha : PermList Γ (fun i => (A i).upper.gens.map (u i)))

include h v he ha

theorem union : PermList Γ (fun i => (spread (A i)).map (u i)) := by
  let l := fun i => representatives (A i)
  let n := fun i => (l i).length
  let f := fun i => (u i).comp (A i).upper.group.subtype
  have w := reps h v he A ha
  have b := Atom.Probe.count (l := l) (f := fun i => f i) w
  have z := Atom.Probe.entries (l := l) (f := fun i => f i) w h.degree
  have g := orbit_read (h.liftFin n) (fun i => v i.1) (fun i => he i.1) (fun i => A i.1)
    (fun i => (l i.1).get i.2) z
  apply Word.congr (Atom.Probe.collect (l := l)
    (fun i a => (Abelian.orbit (N := M i) (A i) a).map (u i)) b g)
  intro i
  simp only [spread,List.map_flatMap,l]

end Abelian

end GI.LogSquared.CentralRAM
end
