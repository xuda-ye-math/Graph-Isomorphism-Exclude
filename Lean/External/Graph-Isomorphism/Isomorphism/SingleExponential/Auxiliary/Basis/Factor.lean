module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Transport

@[expose] public section

/-!
# Factoring a displayed map through an inclusion

Each input basis vector has a known image in the ambient space.
Use the injective inclusion once per row to recover the smaller map.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

namespace Map

variable {α : Type} {Γ : Formula.Context α}
    {p n m l : α → ℕ} [∀ i, Fact (p i).Prime]
    {U V W : α → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod (p i)) (U i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod (p i)) (W i)]
    {a : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (U i)}
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (l i)) (ZMod (p i)) (W i)}
    {T : ∀ i, U i →ₗ[ZMod (p i)] W i} {e : ∀ i, V i →ₗ[ZMod (p i)] W i}

theorem factor (h : Map Γ a c T) (k : Map Γ b c e)
    (hinj : ∀ i, Function.Injective (e i))
    (S : ∀ i, U i →ₗ[ZMod (p i)] V i)
    (he : ∀ i x, T i x = e i (S i x)) : Map Γ a b S := by
  refine ⟨h.source,k.source,h.source.collect _ _ ?_⟩
  apply (k.liftFin n).back (fun z => hinj z.1) (fun z => S z.1 (a z.1 z.2))
  exact ((h.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n)).congr fun z =>
    congrArg (vector (c z.1)) (he z.1 _)

end Map

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
