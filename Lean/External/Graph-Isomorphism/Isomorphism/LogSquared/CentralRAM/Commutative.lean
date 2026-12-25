module

public import Isomorphism.LogSquared.CentralRAM.Action

@[expose] public section

/-! # Emit the complete abelian step in ambient generator order -/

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
variable {ι δ m : α → ℕ} [∀ i, Fact (ι i).Prime] {Y : α → Type} [∀ i, Fintype (Y i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (ι i) (Y i) (δ i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
variable [∀ i, Nontrivial (M i).V]
    (he : ∀ i, IsField ((M i).action.intertwiners ⊤))
    {H : ∀ i, (M i).NormalNode} (A : ∀ i, (M i).AbelianLayer (H i))
    (ha : PermList Γ (fun i => (A i).upper.gens.map (u i)))

include h v he ha

theorem quotient :
    Word Γ (fun i => emit (Central.abelian (A i) (he i)).val) := by
  have t := lifts h v he A ha
  let n := fun i => (M i).gens.length
  apply Word.append (count he A t).put
  apply Atom.Probe.mapTables (l := fun i => (M i).gens)
    (fun i => (Central.abelian (A i) (he i)).val.map) h.count
  exact action (h.liftFin n) (fun z => v z.1) (fun z => he z.1) (fun z => A z.1)
    (Word.liftFin t n) (fun z => (M z.1).gens.get z.2)
    ((h.liftFin n).generator Sigma.snd (Num.finIndex Γ n))

theorem read (hd : ∀ i, 5 ≤ δ i) (r : ℕ) :
    Word Γ (fun i => layer (Central.commutative (a := Chief.tablePower) (r := r) (he i) (A i))) :=
  (quotient h v he A ha).congr fun i => (abelian _ (hd i) _).symm

end Abelian

end GI.LogSquared.CentralRAM
end
