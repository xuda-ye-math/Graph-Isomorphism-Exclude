module

public import Isomorphism.LogSquared.CoordinateRAM.TableSum

@[expose] public section

/-! # Encode the projected matrix by scanning one row of represented matrix units -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

open GI.LogSquared.Coordinates.Native.TensorIndex
variable {k : α → ℕ} {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    {a : ∀ i, V i ≃ₗ[K i] V i}

open GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation.Affine

variable {R : α → Type} {rs : ∀ i, List (R i)}
    (hc : Nonunit.Visible Γ c) (hm : Num Γ (fun i => (rs i).length)) (hn : Num Γ n)
include hc hm hn

theorem rankTable (L : ∀ i, End (K i) (V i) →ₗ[K i] Matrix (R i) (R i) (K i))
    {x : ∀ i, Dual (K i) (V i)} (hx : Entries Γ c b x)
    (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val))
    (units : Spectral.Table (Γ.bindFin n) (fun z => c z.1) (fun z => rs z.1)
      (fun z => L z.1 (axisUnit (b z.1) (j z.1) z.2))) :
    Spectral.Table Γ c rs (fun i => L i (rankRow (b i) (x i) (j i))) := by
  let w := fun i r => x i (b i r) * (x i (b i (j i)))⁻¹
  let A := fun i r => L i (axisUnit (b i) (j i) r)
  have u : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have d := hc.liftFin n
  have hw : Scalar (Γ.bindFin n) (fun z => c z.1) (fun z => w z.1 z.2) :=
    d.mul (fun z => x z.1 (b z.1 z.2)) (fun z => (x z.1 (b z.1 (j z.1)))⁻¹)
      (hx _ u Sigma.snd (Num.finIndex Γ n))
      (d.inverse (fun z => x z.1 (b z.1 (j z.1))) (hx _ u _ (hj.liftFin n)))
  apply Word.congr (tableSum hc hm hn w A hw units)
  intro i
  simp only [rankRow,map_sum,map_smul,w,A]

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
