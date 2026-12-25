module

public import Isomorphism.LogSquared.CentralRAM.Union

@[expose] public section

/-! # Retain one lift per image in last-occurrence order -/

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

open GI.RAM.First.Affine.Chart.Letters
variable {ι δ m : α → ℕ} [∀ i, Fact (ι i).Prime] {Y : α → Type} [∀ i, Fintype (Y i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (ι i) (Y i) (δ i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
variable [∀ i, Nontrivial (M i).V]
    (he : ∀ i, IsField ((M i).action.intertwiners ⊤))
    {H : ∀ i, (M i).NormalNode} (A : ∀ i, (M i).AbelianLayer (H i))
    (ha : PermList Γ (fun i => (A i).upper.gens.map (u i)))

include h v he ha

theorem lifts : PermList Γ (fun i => (distinct (A i)).map (u i)) := by
  let _ : ∀ i, DecidableEq ((M i).V ≃ₗ[ZMod (ι i)] (M i).V) := fun i => valueEq (M i)
  let l := fun i => spread (A i)
  let n := fun i => (l i).length
  let b := fun z : Σ i, Fin (n i) => n z.1
  let f := fun i => (M i).action.left.rangeRestrict
  have g := union h v he A ha
  have len := Atom.Probe.count (l := l) (f := fun i => u i) g
  have e := Atom.Probe.entries (l := l) (f := fun i => u i) g h.degree
  have t := Atom.Probe.entries (l := fun z : Σ i, Fin (n i) => l z.1)
    (f := fun z => u z.1) (Word.liftFin g n) (h.degree.liftFin n)
  have same := test ((h.liftFin n).liftFin b) (fun z => v z.1.1)
    (fun z => (l z.1.1).get z.1.2) (fun z => (l z.1.1).get z.2) (e.liftFin b) t
  apply keep_column (l := l) (fun i => f i) (fun i => u i) h.degree g
  apply (noneFin (len.liftFin n) (p := fun z j => z.2.val < j.val ∧
    f z.1 ((l z.1).get z.2) = f z.1 ((l z.1).get j)) (by
      apply (((Num.finIndex Γ n).liftFin b).iteLt (Num.finIndex (Γ.bindFin n) b)
        same (Num.const _ 0)).congr
      intro z
      split
      · rw [and_iff_right ‹_›]
      · exact (bit_false (fun h => ‹¬_› h.1)).symm)).congr
  intro z
  simp only [Last.fresh,not_and,ne_eq,Fin.lt_def,f]

end Abelian

end GI.LogSquared.CentralRAM
end
