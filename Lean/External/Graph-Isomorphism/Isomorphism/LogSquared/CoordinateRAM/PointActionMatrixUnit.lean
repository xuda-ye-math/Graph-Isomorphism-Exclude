module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionRead

@[expose] public section

/-! # Expand an operator in tensor matrix units without choosing a normalized tensor vector -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
namespace TensorEntry
variable {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}

open GI.Vector.Coordinates.Decompose
variable {n m : α → ℕ} {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    (c : ∀ i, Basis (Fin (n i)) (K i) (V i)) (d : ∀ i, Basis (Fin (m i)) (K i) (V i))

theorem sum_units {F U : Type} [Field F] [AddCommGroup U] [Module F U]
    {q : ℕ} (a : Basis (Fin q) F U) (T : U →ₗ[F] U) (v : U) :
    (∑ s, ∑ r, a.repr (T (a s)) r • Units.matrix a r s v) = T v := by
  have he (s : Fin q) :
      (∑ r, a.repr (T (a s)) r • Units.matrix a r s v) = a.repr v s • T (a s) := by
    conv_rhs => rw [← a.sum_repr (T (a s)),Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ => smul_comm (a.repr (T (a s)) r) (a.repr v s) (a r)
  rw [Finset.sum_congr rfl (fun s _ => he s)]
  simpa only [map_sum,map_smul] using congrArg T (a.sum_repr v)

theorem sum_coeff {F U : Type} [Field F] [AddCommGroup U] [Module F U]
    {q t : ℕ} (a : Basis (Fin q) F U) (d : Basis (Fin t) F U)
    (T : U →ₗ[F] U) (v : U) (j : Fin t) :
    (∑ s, ∑ r, a.repr (T (a s)) r * d.repr (Units.matrix a r s v) j) =
      d.repr (T v) j := by
  simpa only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply] using
    congrArg (d.coord j) (sum_units a T v)

def Coefficients (Γ : Formula.Context α) (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (T : ∀ i, V i →ₗ[K i] V i) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {u : β → α}, Inclusion Γ Δ u →
    ∀ r : ∀ i, Fin (n (u i)), Num Δ (fun i => (r i).val) →
    ∀ s : ∀ i, Fin (n (u i)), Num Δ (fun i => (s i).val) →
    Word Δ (fun i => row (Coordinates.fromBasis (b (u i))).tests
      ((c (u i)).repr (T (u i) (c (u i) (s i))) (r i)))

def UnitEntries (Γ : Formula.Context α) (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {u : β → α}, Inclusion Γ Δ u →
    ∀ r : ∀ i, Fin (n (u i)), Num Δ (fun i => (r i).val) →
    ∀ s : ∀ i, Fin (n (u i)), Num Δ (fun i => (s i).val) →
      Coefficients (fun i => d (u i)) Δ (fun i => b (u i))
        (fun i => Units.matrix (c (u i)) (r i) (s i))

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
