module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionTracePair

@[expose] public section

/-! # Recover a product-basis entry using only native coordinates -/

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

variable {X : α → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {W : ∀ i, X i → Type} [∀ i x, AddCommGroup (W i x)] [∀ i x, Module (K i) (W i x)]
    {w : ∀ i, X i → ℕ} (B : ∀ i x, Basis (Fin (w i x)) (K i) (W i x))
    {m : α → ℕ} (d : ∀ i, Basis (Fin (m i)) (K i) (⨂[K i] x, W i x))
    {l : ∀ i, List (X i)} (hl : ∀ i, Listing (l i))

open GI.Vector.Coordinates.Decompose

variable (T : ∀ i, End (K i) (⨂[K i] x, W i x))

omit [∀ i, DecidableEq (X i)] in
theorem entryFromPairs (h : Nonunit.Visible Γ b) (hm : Num Γ m)
    (p : Pairs B d hl Γ b) (a : Coefficients d Γ b T)
    (r : ∀ i x, Fin (w i x)) (hr : Digits hl Γ r)
    (s : ∀ i x, Fin (w i x)) (hs : Digits hl Γ s) :
    TensorPlay.Scalar Γ b (fun i =>
      (Basis.piTensorProduct (B i)).repr (T i (Basis.piTensorProduct (B i) (s i))) (r i)) := by
  let c := fun i => Basis.piTensorProduct (B i)
  let term := fun i (t u : Fin (m i)) =>
    (d i).repr (Units.matrix (c i) (s i) (r i) (d i t)) u *
      (d i).repr (T i (d i u)) t
  have q : Coefficients d Γ b (fun i => Units.matrix (c i) (s i) (r i)) := by
    intro β Δ u inc
    simp only [c,← Units.tensor_matrix]
    exact p (show Inclusion Γ Γ id from ⟨id,fun _ _ => rfl⟩) s hs r hr inc
  refine Word.congr (f := fun i => row (Coordinates.fromBasis (b i)).tests
    (∑ t, ∑ u, term i t u)) ?_ (fun i => congrArg (row (Coordinates.fromBasis (b i)).tests)
      (trace_pair (c i) (d i) (T i) (r i) (s i)))
  apply fieldSum h hm (fun i t => ∑ u, term i t u)
  intro β Δ e inc t ht
  apply fieldSum (h.weaken inc) (hm.weaken inc) (fun i u => term (e i) (t i) u)
  intro γ Θ f j u hu
  have k : Inclusion Γ Θ (e ∘ f) := ⟨j.port ∘ inc.port,fun i z =>
    (j.value (inc.port i) z).trans (inc.value i (f z))⟩
  exact (h.weaken k).mul _ _ (q k u hu (fun i => t (f i)) (ht.weaken j))
    (a k (fun i => t (f i)) (ht.weaken j) u hu)

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
