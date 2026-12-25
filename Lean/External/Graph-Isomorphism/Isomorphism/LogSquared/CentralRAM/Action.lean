module

public import Isomorphism.LogSquared.CentralRAM.Points

@[expose] public section

/-! # Read the complete short permutation of an abelian layer -/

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
    (hc : PermList Γ (fun i => (distinct (A i)).map (u i)))

include h v hc

theorem index (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i)))
    (b : ∀ i, (roster (A i) (he i)).Index) (hb : Num Γ (fun i => (b i).val)) :
    Num Γ (fun i => ((Central.abelian (A i) (he i)).val.map (g i) (b i)).val) := by
  let n := fun i => (roster (A i) (he i)).points.length
  let p := fun i => preimage (A i) (he i)
  have r := access h he A hc b hb
  have z := twist_read h (fun i => p i (b i)) (fun i => (g i)⁻¹) r
    (Word.congr (hg.inv h.degree) (fun i => by simp only [map_inv]))
  have t := access (h.liftFin n) (fun z => he z.1) (fun z => A z.1) (Word.liftFin hc n)
    Sigma.snd (Num.finIndex Γ n)
  apply GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.locate (count he A hc)
  apply (test (h.liftFin n) (fun z => v z.1) (fun z => p z.1 z.2)
    (fun z => twist (p z.1 (b z.1)) (g z.1)⁻¹) t (z.liftFin n)).congr
  intro i
  exact congrArg bit (propext (at_row (A i.1) (he i.1) _ _ _))

theorem action (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Scan.Table Γ (fun i => (Central.abelian (A i) (he i)).val.map (g i)) := by
  let n := fun i => (roster (A i) (he i)).points.length
  apply Scan.table (count he A hc)
  exact index (h.liftFin n) (fun z => v z.1) (fun z => he z.1) (fun z => A z.1)
    (Word.liftFin hc n) (fun z => g z.1) (hg.liftFin n) Sigma.snd (Num.finIndex Γ n)

end Abelian

end GI.LogSquared.CentralRAM
end
