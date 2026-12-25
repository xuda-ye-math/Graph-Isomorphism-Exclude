module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Cartesian

@[expose] public section

/-!
# Projection and subtraction of ordered blocks

Recover the requested block from the displayed vector before
composing with any further maps.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

open GI.Auxiliary.Residue.Diagonal

variable {α : Type} {Γ : Formula.Context α} {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {A B : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    [∀ i, Ring (B i)] [∀ i, Algebra (ZMod (p i)) (B i)]
    {a : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (B i)}

theorem Shown.projections (ha : Shown Γ a) (hb : Shown Γ b) :
    Map Γ (fun i => productBasis (a i) (b i)) a
      (fun i => LinearMap.fst (ZMod (p i)) (A i) (B i)) ∧
    Map Γ (fun i => productBasis (a i) (b i)) b
      (fun i => LinearMap.snd (ZMod (p i)) (A i) (B i)) := by
  let s := fun i => n i + m i
  have h := ha.product hb
  obtain ⟨hx,hy⟩ := parts (ha.liftFin s) ((h.liftFin s).entry Sigma.snd (Num.finIndex Γ s))
  exact ⟨⟨h,ha,h.collect a _ hx⟩,⟨h,hb,h.collect b _ hy⟩⟩

theorem Map.sub {f g : ∀ i, A i →ₗ[ZMod (p i)] B i}
    (hf : Map Γ a b f) (hg : Map Γ a b g) : Map Γ a b (fun i => f i - g i) := by
  refine ⟨hf.source,hf.target,hf.source.collect _ _ ?_⟩
  exact Elimination.sub_row (hf.source.prime.liftFin n)
    ((hf.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n))
    ((hg.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n))

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
