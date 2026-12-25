module

public import Isomorphism.LogSquared.FrameRAM.FactorCompare

@[expose] public section

/-! # Assemble a field map from its action on variable prime vectors -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.SingleExponential.Operators.LabelOrder
open GI.Auxiliary.Residue
open Blocks.Motion
namespace Splitting

theorem mapFromValues {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {K L : α → Type} [∀ i, Field (K i)] [∀ i, Field (L i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (L i)]
    {a : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (L i)}
    (d : Shown Γ a) (e : Shown Γ b) (f : ∀ i, K i ≃ₐ[ZMod (p i)] L i)
    (send : ∀ (m : α → ℕ) (v : ∀ z : Σ i, Fin (m i), K z.1),
      Word (Γ.bindFin m) (fun z => vector (a z.1) (v z)) →
      Word (Γ.bindFin m) (fun z => vector (b z.1) (f z.1 (v z)))) :
    Map Γ a b (fun i => (f i).toLinearMap) :=
  ⟨d,e,d.collect b (fun i => (f i).toLinearMap)
    (send n (fun z => a z.1 z.2) ((d.liftFin n).entry Sigma.snd (Num.finIndex Γ n)))⟩

end Splitting

end GI.LogSquared.FrameRAM
end
