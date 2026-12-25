module

public import Isomorphism.LogSquared.ModelRAM.Exponent

@[expose] public section

/-! # Exact determinant computation within the trial matrix budget -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.LabelScheme (bit_forall bit_exists)
variable {u : α → Format} {m : α → ℕ}
    {v w : ∀ i, Fin (m i) → (u i).K}
    {A B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (u i).K}

theorem Grid.term (h : Grid Γ u m A) (s : Space Γ u m)
    {p : ∀ i, Equiv.Perm (Fin (m i))} (hp : Scan.Table Γ p) :
    Scalar Γ u (fun i => (((p i).sign : ℤ) : (u i).K) * ∏ j, A i (p i j) j) := by
  have j := Num.finIndex Γ m
  have row := (h.lift m).get (fun z => p z.1 z.2) ((hp.liftFin m).apply (j := Sigma.snd) j)
  exact (signed s hp).mul (Scalar.prod s.field s.dim (fun i k => A i (p i k) k)
    (row.get Sigma.snd j)) s.field

theorem Grid.det (h : Grid Γ u m A) (s : Space Γ u m) (pos : ∀ i, 0 < m i) :
    Scalar Γ u (fun i => (A i).det) := by
  let n := fun i => (bijections (m i)).length
  let f := fun i (p : Equiv.Perm (Fin (m i))) =>
    ((p.sign : ℤ) : (u i).K) * ∏ j, A i (p j) j
  have r := (h.lift n).term (s.lift n) (s.permutations pos)
  apply (Scalar.sum s.field (s.bijections pos).count
    (fun i j => f i (numbering (m i) j)) r).congr
  intro i
  rw [Matrix.det_apply']
  exact Fintype.sum_equiv (numbering (m i)) _ _ (fun _ => rfl)

end GI.LogSquared.Wide.Wire.ModelPlay
end
