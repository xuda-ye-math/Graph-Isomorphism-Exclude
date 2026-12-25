module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionLinearExpansion

@[expose] public section

/-! # Compute a linear image from the images of individual matrix units -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

namespace OldTape
open Module GI.RAM.Quartic GI.FiniteAlgebra GI.RAM.Quartic.Elimination
open GI.LogSquared.Coordinates.Native.TensorIndex
open scoped TensorProduct
variable {p k n : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    (hc : Nonunit.Visible Γ c) (hn : Num Γ n)

variable {R : α → Type} {rs : ∀ i, List (R i)}
    (hm : Num Γ (fun i => (rs i).length))
    (L : ∀ i, End (K i) (V i) →ₗ[K i] Matrix (R i) (R i) (K i))
    (A : ∀ i, End (K i) (V i))

set_option maxHeartbeats 550000 in
include hc hm hn in
theorem linearTable (ha : Table Γ c b A)
    (units : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ r s : ∀ z, Fin (n (e z)), Num Δ (fun z => (r z).val) →
      Num Δ (fun z => (s z).val) →
      Spectral.Table Δ (fun z => c (e z)) (fun z => rs (e z))
        (fun z => L (e z) (axisUnit (b (e z)) (r z) (s z)))) :
    Spectral.Table Γ c rs (fun i => L i (A i)) := by
  let m := fun i => n i * n i
  let u := fun i (j : Fin (m i)) => (finProdFinEquiv.symm j : Fin (n i) × Fin (n i))
  let w := fun i (j : Fin (m i)) =>
    LinearMap.toMatrixAlgEquiv (b i) (A i) (u i j).1 (u i j).2
  let B := fun i (j : Fin (m i)) => L i (axisUnit (b i) (u i j).1 (u i j).2)
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have len : Num Γ (fun i => (List.finRange (n i)).length) :=
    hn.congr fun _ => List.length_finRange.symm
  let r := fun z : Σ i, Fin (m i) => (u z.1 z.2).1
  let s := fun z : Σ i, Fin (m i) => (u z.1 z.2).2
  have hr := TensorPlay.halves (hn.liftFin m) Sigma.snd (Num.finIndex Γ m)
  have hw := Spectral.Table.entry (Γ := Γ.bindFin m) (r := r) (s := s)
    (rs := fun z => List.finRange (n z.1)) (b := fun z => c z.1)
    (A := fun z => LinearMap.toMatrixAlgEquiv (b z.1) (A z.1))
    (ha.liftFin m) (hc.liftFin m) (len.liftFin m)
    (Spectral.At.ofFin (r := r) hr.1) (Spectral.At.ofFin (r := s) hr.2)
  have hu := units inc r s hr.1 hr.2
  have result := TensorPlay.tableSum (n := m) (rs := rs) hc hm (hn.mul hn) w B hw hu
  exact result.congr fun i => congrArg (Spectral.encode (c i) (rs i))
    (flatExpansion (b i) (A i) (L i))

end OldTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
