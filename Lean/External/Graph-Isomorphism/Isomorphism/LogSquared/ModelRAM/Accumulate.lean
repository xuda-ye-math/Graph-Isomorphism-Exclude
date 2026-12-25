module

public import Isomorphism.LogSquared.ModelRAM.ScalarLoop

@[expose] public section

/-! # Bounded sums and products over selected field elements -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

variable {u : α → Format} {x y : ∀ i, (u i).K}
variable {n : α → ℕ}

theorem Scalar.sum (s : Supply Γ u) (hn : Num Γ n)
    (f : ∀ i, Fin (n i) → (u i).K)
    (hf : Scalar (Γ.bindFin n) (fun z => u z.1) (fun z => f z.1 z.2)) :
    Scalar Γ u (fun i => ∑ j, f i j) := by
  let g := fun i (j : ℕ) => if h : j < n i then f i ⟨j,h⟩ else 0
  let v := fun i k => ∑ j ∈ Finset.range k, g i j
  have h : Scalar Γ u (fun i => v i (n i)) := by
    apply scalar_loop s hn v (s.null.congr fun i => by simp [v])
    intro Δ inc w
    apply (w.add (hf.weaken inc) ((s.lift n).weaken inc)).congr
    intro i
    simp only [v,Finset.sum_range_succ,g,dite_eq_left i.2.isLt,Fin.eta]
  apply h.congr
  intro i
  dsimp only [v]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [g,dite_eq_left (Fin.isLt _),Fin.eta]

theorem Scalar.prod (s : Supply Γ u) (hn : Num Γ n)
    (f : ∀ i, Fin (n i) → (u i).K)
    (hf : Scalar (Γ.bindFin n) (fun z => u z.1) (fun z => f z.1 z.2)) :
    Scalar Γ u (fun i => ∏ j, f i j) := by
  let g := fun i (j : ℕ) => if h : j < n i then f i ⟨j,h⟩ else 1
  let v := fun i k => ∏ j ∈ Finset.range k, g i j
  have h : Scalar Γ u (fun i => v i (n i)) := by
    apply scalar_loop s hn v (s.unit.congr fun i => by simp [v])
    intro Δ inc w
    apply (w.mul (hf.weaken inc) ((s.lift n).weaken inc)).congr
    intro i
    simp only [v,Finset.prod_range_succ,g,dite_eq_left i.2.isLt,Fin.eta]
  apply h.congr
  intro i
  dsimp only [v]
  rw [← Fin.prod_univ_eq_prod_range]
  simp only [g,dite_eq_left (Fin.isLt _),Fin.eta]

end GI.LogSquared.Wide.Wire.ModelPlay
end
