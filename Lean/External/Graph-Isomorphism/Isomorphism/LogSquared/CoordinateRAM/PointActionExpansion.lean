module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMatrixUnit

@[expose] public section

/-! # Compute native matrix entries by contracting against the tensor units -/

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

theorem fieldSum {n : α → ℕ} (h : Nonunit.Visible Γ b) (hn : Num Γ n)
    (f : ∀ i, Fin (n i) → K i)
    (read : ∀ {β : Type} {Δ : Formula.Context β} (u : β → α), Inclusion Γ Δ u →
      ∀ j : ∀ i, Fin (n (u i)), Num Δ (fun i => (j i).val) →
      Word Δ (fun i => row (Coordinates.fromBasis (b (u i))).tests (f (u i) (j i)))) :
    Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests (∑ j, f i j)) :=
  Factor.field_sum h hn f (read (Δ := Γ.bindFin n) Sigma.fst ⟨some,fun _ _ => rfl⟩
    Sigma.snd (Num.finIndex Γ n))

theorem expand (T : ∀ i, V i →ₗ[K i] V i) (h : Nonunit.Visible Γ b) (hn : Num Γ n)
    (u : UnitEntries c d Γ b) (a : Coefficients c Γ b T) : Coefficients d Γ b T := by
  intro β Δ e inc j hj k hk
  let term := fun i (s r : Fin (n i)) (x y : Fin (m i)) =>
    (c i).repr (T i (c i s)) r * (d i).repr (Units.matrix (c i) r s (d i y)) x
  refine Word.congr (f := fun i => row (Coordinates.fromBasis (b (e i))).tests
    (∑ s, ∑ r, term (e i) s r (j i) (k i))) ?_ (fun i => congrArg
      (row (Coordinates.fromBasis (b (e i))).tests)
      (sum_coeff (c (e i)) (d (e i)) (T (e i)) (d (e i) (k i)) (j i)))
  apply fieldSum (h.weaken inc) (hn.weaken inc)
    (fun i s => ∑ r, term (e i) s r (j i) (k i))
  intro γ Θ t it s hs
  have z : Inclusion Γ Θ (e ∘ t) := ⟨it.port ∘ inc.port,fun i x =>
    (it.value (inc.port i) x).trans (inc.value i (t x))⟩
  apply fieldSum (h.weaken z) (hn.weaken z)
    (fun i r => term (e (t i)) (s i) r (j (t i)) (k (t i)))
  intro δ Λ f jf r hr
  have w : Inclusion Γ Λ (e ∘ t ∘ f) := ⟨jf.port ∘ z.port,fun i x =>
    (jf.value (z.port i) x).trans (z.value i (f x))⟩
  have ha := a w r hr (fun i => s (f i)) (hs.weaken jf)
  have hu := u w r hr (fun i => s (f i)) (hs.weaken jf)
    (show Inclusion Λ Λ id from ⟨id,fun _ _ => rfl⟩)
    (fun i => j (t (f i))) ((hj.weaken it).weaken jf)
    (fun i => k (t (f i))) ((hk.weaken it).weaken jf)
  exact (h.weaken w).mul _ _ ha hu

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
